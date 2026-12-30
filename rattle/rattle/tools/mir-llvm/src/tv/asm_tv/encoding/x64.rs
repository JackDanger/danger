//! Small independent decoder for the x86-64 instructions we lift. The
//! symbolic engine still consumes Intel syntax, after matching every
//! operand and the exact end of the instruction to its object bytes.
use super::{Insn, number};

const GPRS: [[&str; 16]; 4] = [
    [
        "al", "cl", "dl", "bl", "spl", "bpl", "sil", "dil", "r8b", "r9b", "r10b", "r11b", "r12b",
        "r13b", "r14b", "r15b",
    ],
    [
        "ax", "cx", "dx", "bx", "sp", "bp", "si", "di", "r8w", "r9w", "r10w", "r11w", "r12w",
        "r13w", "r14w", "r15w",
    ],
    [
        "eax", "ecx", "edx", "ebx", "esp", "ebp", "esi", "edi", "r8d", "r9d", "r10d", "r11d",
        "r12d", "r13d", "r14d", "r15d",
    ],
    [
        "rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi", "r8", "r9", "r10", "r11", "r12",
        "r13", "r14", "r15",
    ],
];
const ALU: [&str; 8] = ["add", "or", "adc", "sbb", "and", "sub", "xor", "cmp"];
const COND: [&str; 16] = [
    "o", "no", "b", "ae", "e", "ne", "be", "a", "s", "ns", "p", "np", "l", "ge", "le", "g",
];

struct Reader<'a> {
    bytes: &'a [u8],
    rex: u8,
    prefix: u8,
}

impl Reader<'_> {
    fn byte(&mut self) -> Option<u8> {
        let (b, rest) = self.bytes.split_first()?;
        self.bytes = rest;
        Some(*b)
    }

    // Sign extension is also correct for equal widths, modulo 2^bits.
    fn literal(&mut self, len: u32) -> Option<u64> {
        let mut x = 0u64;
        for n in 0..len {
            x |= u64::from(self.byte()?) << (8 * n);
        }
        let shift = 64 - 8 * len;
        Some(((x << shift) as i64 >> shift) as u64)
    }

    fn width(&self) -> u32 {
        if self.rex & 8 != 0 {
            64
        } else if self.prefix == 0x66 {
            16
        } else {
            32
        }
    }

    fn reg(&self, bits: u32, index: u8) -> String {
        let n = usize::from(index);
        if bits == 128 {
            format!("xmm{n}")
        } else if self.rex == 0 && bits == 8 && (4..8).contains(&n) {
            ["ah", "ch", "dh", "bh"][n - 4].into()
        } else {
            GPRS[(bits / 8).trailing_zeros() as usize][n].into()
        }
    }

    fn r(&self, m: u8, bits: u32) -> String {
        self.reg(bits, ((m >> 3) & 7) | ((self.rex & 4) << 1))
    }

    fn b(&self, code: u8) -> u8 {
        (code & 7) | ((self.rex & 1) << 3)
    }

    fn address(&mut self, m: u8) -> Option<String> {
        let mode = m >> 6;
        if mode == 3 {
            return None;
        }
        let mut addr = String::new();
        let mut disp = [0, 1, 4][mode as usize];
        if m & 7 == 4 {
            let sib = self.byte()?;
            if mode == 0 && sib & 7 == 5 {
                disp = 4;
            } else {
                addr = self.reg(64, self.b(sib));
            }
            let x = ((sib >> 3) & 7) | ((self.rex & 2) << 2);
            if x != 4 {
                if !addr.is_empty() {
                    addr.push_str(" + ");
                }
                let scale = 1 << (sib >> 6);
                if scale > 1 {
                    addr.push_str(&format!("{scale}*"));
                }
                addr.push_str(&self.reg(64, x));
            }
        } else if mode == 0 && m & 7 == 5 {
            addr.push_str("rip");
            disp = 4;
        } else {
            addr = self.reg(64, self.b(m));
        }
        if disp != 0 {
            let n = self.literal(disp)? as i64;
            if addr.is_empty() {
                addr = n.to_string();
            } else if n != 0 {
                let sign = if n < 0 { '-' } else { '+' };
                addr.push_str(&format!(" {sign} {}", n.unsigned_abs()));
            }
        }
        Some(format!("[{addr}]"))
    }

    fn rm(&mut self, m: u8, bits: u32) -> Option<String> {
        if m >> 6 == 3 {
            return Some(self.reg(bits, self.b(m)));
        }
        let size = match bits {
            8 => "byte",
            16 => "word",
            32 => "dword",
            64 => "qword",
            128 => "xmmword",
            _ => return None,
        };
        Some(format!("{size} ptr {}", self.address(m)?))
    }

    fn simd(&mut self, op: u8, m: u8) -> Option<Expected> {
        let (name, reverse, bits) = match (self.prefix, op) {
            (0x66, 0x6f | 0x7f) => ("movdqa", op == 0x7f, 128),
            (0xf3, 0x6f | 0x7f) => ("movdqu", op == 0x7f, 128),
            (0xf3, 0x7e) => ("movq", false, 64),
            (0x66, 0xd6) => ("movq", true, 64),
            (0x66, 0xfc) => ("paddb", false, 128),
            (0x66, 0x74) => ("pcmpeqb", false, 128),
            (0x66, 0xdb) => ("pand", false, 128),
            (0x66, 0xdf) => ("pandn", false, 128),
            (0x66, 0xda) => ("pminub", false, 128),
            (0x66, 0xde) => ("pmaxub", false, 128),
            _ => return None,
        };
        let r = self.r(m, 128);
        let other = self.rm(m, if m >> 6 == 3 { 128 } else { bits })?;
        Some(if reverse {
            op2(name, other, r)
        } else {
            op2(name, r, other)
        })
    }

    fn escape(&mut self) -> Option<Expected> {
        let opcode = self.byte()?;
        // BSWAP embeds the destination register in the opcode, without
        // a ModR/M byte. The 16-bit operand size has undefined results.
        if self.prefix == 0 && (0xc8..=0xcf).contains(&opcode) {
            return Some(op1("bswap", self.reg(self.width(), self.b(opcode))));
        }
        let m = self.byte()?;
        let width = self.width();
        let r = self.r(m, width);
        if self.prefix != 0xf3 {
            let cc = COND[(opcode & 15) as usize];
            match opcode {
                0x40..=0x4f => return Some(op2(&format!("cmov{cc}"), r, self.rm(m, width)?)),
                0x90..=0x9f => return Some(op1(&format!("set{cc}"), self.rm(m, 8)?)),
                0xaf => return Some(op2("imul", r, self.rm(m, width)?)),
                0xa3 => return Some(op2("bt", self.rm(m, width)?, r)),
                0xba if (m >> 3) & 7 == 4 => {
                    return Some(op1("bt", self.rm(m, width)?).imm(self.literal(1)?, 8));
                }
                0xb6 | 0xb7 | 0xbe | 0xbf => {
                    let src = if opcode & 1 == 0 { 8 } else { 16 };
                    let op = if opcode < 0xbe { "movzx" } else { "movsx" };
                    return Some(op2(op, r, self.rm(m, src)?));
                }
                _ => {}
            }
        }
        self.simd(opcode, m)
    }

    fn scalar(&mut self, op: u8) -> Option<Expected> {
        let width = self.width();
        let size = if op & 1 == 0 { 8 } else { width };
        let alu = ALU[((op >> 3) & 7) as usize];
        match op {
            0x00..=0x3d if op & 7 <= 3 => {
                let m = self.byte()?;
                let a = self.rm(m, size)?;
                let b = self.r(m, size);
                Some(if op & 2 == 0 {
                    op2(alu, a, b)
                } else {
                    op2(alu, b, a)
                })
            }
            0x00..=0x3d | 0xa8 | 0xa9 if op & 7 <= 5 => {
                let name = if op >= 0xa8 { "test" } else { alu };
                Some(op1(name, self.reg(size, 0)).imm(self.literal((size / 8).min(4))?, size))
            }
            0xb0..=0xbf => {
                let bits = if op < 0xb8 { 8 } else { width };
                let dst = self.reg(bits, self.b(op));
                let name = if bits == 64 { "movabs" } else { "mov" };
                Some(op1(name, dst).imm(self.literal(bits / 8)?, bits))
            }
            0x50..=0x5f if self.prefix == 0 => {
                let name = if op < 0x58 { "push" } else { "pop" };
                Some(op1(name, self.reg(64, self.b(op))))
            }
            0x99 if width != 16 => Some(Expected {
                op: if width == 64 { "cqo" } else { "cdq" }.into(),
                args: Vec::new(),
                immediate: None,
            }),
            0x63 if width == 64 => {
                let m = self.byte()?;
                Some(op2("movsxd", self.r(m, 64), self.rm(m, 32)?))
            }
            0x69 | 0x6b => {
                let m = self.byte()?;
                let size = if op == 0x6b { 1 } else { (width / 8).min(4) };
                Some(
                    op2("imul", self.r(m, width), self.rm(m, width)?)
                        .imm(self.literal(size)?, width),
                )
            }
            0x80 | 0x81 | 0x83 | 0xc6 | 0xc7 | 0xf6 | 0xf7 => {
                let m = self.byte()?;
                let group = (m >> 3) & 7;
                let name = match op {
                    0x80 | 0x81 | 0x83 => ALU[group as usize],
                    0xc6 | 0xc7 if group == 0 => "mov",
                    0xf6 | 0xf7 if group == 0 => "test",
                    0xf6 | 0xf7 => {
                        let name = match group {
                            2 => "not",
                            3 => "neg",
                            4 => "mul",
                            5 => "imul",
                            6 => "div",
                            7 => "idiv",
                            _ => return None,
                        };
                        return Some(op1(name, self.rm(m, size)?));
                    }
                    _ => return None,
                };
                let len = if op == 0x83 { 1 } else { (size / 8).min(4) };
                Some(op1(name, self.rm(m, size)?).imm(self.literal(len)?, size))
            }
            0x84 | 0x85 | 0x88..=0x8b => {
                let m = self.byte()?;
                let a = self.rm(m, size)?;
                let b = self.r(m, size);
                let name = if op < 0x88 { "test" } else { "mov" };
                Some(if op & 2 == 0 {
                    op2(name, a, b)
                } else {
                    op2(name, b, a)
                })
            }
            0x8d => {
                let m = self.byte()?;
                Some(op2("lea", self.r(m, width), self.address(m)?))
            }
            0xc0 | 0xc1 | 0xd0..=0xd3 => {
                let m = self.byte()?;
                let name = match (m >> 3) & 7 {
                    0 => "rol",
                    1 => "ror",
                    4 => "shl",
                    5 => "shr",
                    7 => "sar",
                    _ => return None,
                };
                let dst = self.rm(m, size)?;
                Some(match op {
                    0xc0 | 0xc1 => op1(name, dst).imm(self.literal(1)?, 8),
                    0xd0 | 0xd1 => op1(name, dst),
                    _ => op2(name, dst, "cl".into()),
                })
            }
            0xfe | 0xff => {
                let m = self.byte()?;
                let name = match (m >> 3) & 7 {
                    0 => "inc",
                    1 => "dec",
                    _ => return None,
                };
                Some(op1(name, self.rm(m, size)?))
            }
            _ => None,
        }
    }
}

struct Expected {
    op: String,
    args: Vec<String>,
    immediate: Option<(u64, u32)>,
}

fn op1(op: &str, a: String) -> Expected {
    Expected {
        op: op.into(),
        args: vec![a],
        immediate: None,
    }
}

fn op2(op: &str, a: String, b: String) -> Expected {
    Expected {
        op: op.into(),
        args: vec![a, b],
        immediate: None,
    }
}

impl Expected {
    fn imm(mut self, value: u64, bits: u32) -> Self {
        self.immediate = Some((value, bits));
        self
    }

    fn agrees(&self, i: &Insn) -> bool {
        if self.op != i.op || !i.args.starts_with(&self.args) {
            return false;
        }
        match (self.immediate, &i.args[self.args.len()..]) {
            (None, []) => true,
            (Some((n, bits)), [s]) => {
                number(s).is_ok_and(|m| (m ^ n) & (u64::MAX >> (64 - bits)) == 0)
            }
            _ => false,
        }
    }
}

pub(super) fn check(i: &Insn, bytes: &[u8]) -> Option<bool> {
    let mut r = Reader {
        bytes,
        rex: 0,
        prefix: 0,
    };
    let mut op = r.byte()?;
    let mut padding_only = false;
    let mut repeat = false;
    while matches!(op, 0x66 | 0x2e | 0xf3) {
        repeat |= op == 0xf3;
        padding_only |= r.prefix != 0 || op == 0x2e;
        r.prefix = op;
        op = r.byte()?;
    }
    if (0x40..=0x4f).contains(&op) {
        r.rex = op;
        op = r.byte()?;
    }
    // Even a no-op must consume exactly its own bytes. Reject PAUSE,
    // XCHG with an extended register, and unsupported prefix combinations.
    if op == 0x90 && r.rex == 0 && !repeat {
        return Some(i.op == "nop" && r.bytes.is_empty());
    }
    if op == 0x0f && r.bytes.first() == Some(&0x1f) && !repeat {
        r.byte()?;
        let m = r.byte()?;
        if m & 0x38 != 0 {
            return None;
        }
        r.rm(m, r.width())?;
        return Some(i.op == "nop" && r.bytes.is_empty());
    }
    if padding_only {
        return None;
    }
    let expected = if op == 0x0f {
        r.escape()?
    } else if r.prefix == 0xf3 {
        return None;
    } else {
        r.scalar(op)?
    };
    Some(r.bytes.is_empty() && expected.agrees(i))
}
