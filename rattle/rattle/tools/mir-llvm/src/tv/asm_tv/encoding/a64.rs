//! Encode the parsed A64 operands again before interpreting them. Every
//! field must match the word in the text section. No external assembler,
//! relocation processing or output formatting is involved. Unknown operand
//! forms are handled like unknown instructions by the path checker.
use super::{Insn, number};

fn reg(name: &str, kind: char) -> Option<u32> {
    let field = name.strip_prefix(kind)?;
    if matches!(kind, 'w' | 'x') && field == "zr" {
        return Some(31);
    }
    if field.len() > 1 && field.starts_with(['0', '+']) {
        return None;
    }
    let n: u32 = field.parse().ok()?;
    (n < 32 && (n < 31 || !matches!(kind, 'w' | 'x'))).then_some(n)
}

fn imm(s: &str) -> Option<u64> {
    number(s.strip_prefix('#')?).ok()
}

fn unsigned(s: &str, bits: u32) -> Option<u32> {
    let n = imm(s)?;
    (n < (1 << bits)).then_some(n as u32)
}

fn signed(n: i64, bits: u32) -> Option<u32> {
    let limit = 1 << (bits - 1);
    (-limit..limit)
        .contains(&n)
        .then_some(n as u32 & ((1 << bits) - 1))
}

fn condition(name: &str) -> Option<u32> {
    let name = match name {
        "cs" => "hs",
        "cc" => "lo",
        c => c,
    };
    [
        "eq", "ne", "hs", "lo", "mi", "pl", "vs", "vc", "hi", "ls", "ge", "lt", "gt", "le",
    ]
    .iter()
    .position(|c| *c == name)
    .map(|v| v as u32)
}

// An A64 logical immediate repeats a rotated nonempty run of ones
// in a power-of-two element. The element cannot be entirely ones.
// Return the N:immr:imms fields in their final instruction positions.
fn mask(value: u64, bits: u32) -> Option<u32> {
    let all = u64::MAX >> (64 - bits);
    let value = value & all;
    if value == 0 || value == all {
        return None;
    }
    for size in [2, 4, 8, 16, 32, 64] {
        if size > bits {
            break;
        }
        let low = u64::MAX >> (64 - size);
        let element = value & low;
        if element * (all / low) != value {
            continue;
        }
        let ones = element.count_ones();
        let base = (1_u64 << ones) - 1;
        let repeated = base * (u64::MAX / low);
        for rotate in 0..size {
            if repeated.rotate_right(rotate) & low == element {
                let s = (!(2 * size - 1) & 63) | (ones - 1);
                return Some(u32::from(size == 64) << 22 | rotate << 16 | s << 10);
            }
        }
        return None;
    }
    None
}

fn vector(i: &Insn, op: &str, lanes: &str, apple: bool) -> Option<u32> {
    let q = match lanes {
        "16b" => 1 << 30,
        "8b" => 0,
        _ => return None,
    };
    let v = |s: &str| {
        if apple {
            reg(s, 'v')
        } else {
            let (s, suffix) = s.split_once('.')?;
            (suffix == lanes).then_some(())?;
            reg(s, 'v')
        }
    };
    match (op, i.operands().as_slice()) {
        ("movi", [d, value]) => {
            let x = unsigned(value, 8)?;
            Some(0x0f00_e400 | q | (x >> 5) << 16 | (x & 31) << 5 | v(d)?)
        }
        (_, [d, n, m]) => {
            let base = match op {
                "add" => 0x0e20_8400,
                "and" => 0x0e20_1c00,
                "cmhi" => 0x2e20_3400,
                _ => return None,
            };
            Some(base | q | v(m)? << 16 | v(n)? << 5 | v(d)?)
        }
        _ => None,
    }
}

fn memory(op: &str, args: &[&str]) -> Option<u32> {
    let pair = matches!(op, "ldp" | "stp");
    let (regs, rest) = args.split_at_checked(if pair { 2 } else { 1 })?;
    let (address, post) = rest.split_first()?;
    let inner = address.strip_prefix('[')?.strip_suffix(']')?;
    let fields: Vec<_> = inner.split(',').map(str::trim).collect();
    let (base, index) = fields.split_first()?;
    // Rn = 31 names SP for memory addressing, never XZR.
    let rn = match *base {
        "sp" if matches!(op, "strb" | "ldrb") && post.is_empty() => 31,
        "xzr" => return None,
        _ => reg(base, 'x')?,
    };
    let kind = regs[0].chars().next()?;
    let load = u32::from(op.starts_with("ld")) << 22;
    let bits = load | rn << 5 | reg(regs[0], kind)?;
    if pair {
        let (opcode, step) = match kind {
            'w' => (0x2900_0000, 4),
            'x' => (0xa900_0000, 8),
            'd' => (0x6d00_0000, 8),
            'q' => (0xad00_0000, 16),
            _ => return None,
        };
        let (base, offset) = match (index, post) {
            ([], []) => (opcode, 0),
            ([s], []) => (opcode, imm(s)? as i64),
            ([], [s]) => (opcode - 0x0080_0000, imm(s)? as i64),
            _ => return None,
        };
        if offset % step != 0 {
            return None;
        }
        return Some(base | bits | reg(regs[1], kind)? << 10 | signed(offset / step, 7)? << 15);
    }
    let (opcode, scale) = match (kind, op.ends_with('b')) {
        ('w', true) => (0x3900_0000, 1),
        ('w', false) => (0xb900_0000, 4),
        ('x', false) => (0xf900_0000, 8),
        ('s', false) => (0xbd00_0000, 4),
        ('d', false) => (0xfd00_0000, 8),
        ('q', false) => (0x3d80_0000, 16),
        _ => return None,
    };
    let offset_op = opcode & !0x0100_0000;
    let addr = match (index, post) {
        ([], []) => opcode,
        ([s], []) if s.starts_with('#') => {
            let value = imm(s)?;
            if !value.is_multiple_of(scale) || value / scale >= 4096 {
                return None;
            }
            opcode | ((value / scale) as u32) << 10
        }
        ([s], []) => offset_op | 0x0020_6800 | reg(s, 'x')? << 16,
        ([], [s]) => offset_op | 0x400 | signed(imm(s)? as i64, 9)? << 12,
        _ => return None,
    };
    Some(bits | addr)
}

// ADD/SUB and logical instructions share the shifted register layout.
// In the immediate and extended forms register 31 sometimes denotes SP.
fn binary(op: &str, kind: char, d: u32, n: u32, rhs: &str, extra: &[&str]) -> Option<u32> {
    let (logical, flag) = match op {
        "add" => (false, 0),
        "adds" | "cmn" => (false, 1),
        "sub" => (false, 2),
        "subs" | "cmp" => (false, 3),
        "and" => (true, 0),
        "orr" | "mov" => (true, 1),
        "eor" => (true, 2),
        "tst" => (true, 3),
        _ => return None,
    };
    let width = if kind == 'x' { 64 } else { 32 };
    let rd_sp = d == 31 && if logical { flag != 3 } else { flag & 1 == 0 };
    let head = (flag << 29) | n << 5 | d;
    if rhs.starts_with('#') {
        if rd_sp {
            return None;
        }
        let fields = if logical {
            if !extra.is_empty() {
                return None;
            }
            0x1200_0000 | mask(imm(rhs)?, width)?
        } else {
            if n == 31 {
                return None;
            }
            let shift = match extra {
                [] => 0,
                [s] if imm(s.strip_prefix("lsl ")?)? == 12 => 1 << 22,
                _ => return None,
            };
            0x1100_0000 | shift | unsigned(rhs, 12)? << 10
        };
        return Some(head | fields);
    }
    if !logical
        && let [ext] = extra
        && !ext.contains(' ')
    {
        // In extended-register arithmetic Rn=31 denotes SP and Rd=31
        // denotes SP for ADD/SUB. Neither is a general-purpose value.
        if rd_sp || n == 31 {
            return None;
        }
        let option = match *ext {
            "uxtb" => 0,
            "uxth" => 1,
            "uxtw" if kind == 'x' => 2,
            "sxtb" => 4,
            "sxth" => 5,
            "sxtw" if kind == 'x' => 6,
            _ => return None,
        };
        return Some(head | 0x0b20_0000 | reg(rhs, 'w')? << 16 | option << 13);
    }
    let m = reg(rhs, kind)?;
    let shift = match extra {
        [] => 0,
        [s] => {
            let (op, imm) = s.split_once(' ')?;
            let how = match op {
                "lsl" => 0,
                "lsr" => 1,
                "asr" => 2,
                "ror" if logical => 3,
                _ => return None,
            };
            how << 22 | unsigned(imm, if width == 64 { 6 } else { 5 })? << 10
        }
        _ => return None,
    };
    Some(head | if logical { 0x0a00_0000 } else { 0x0b00_0000 } | shift | m << 16)
}

pub(super) fn encode(i: &Insn) -> Option<u32> {
    use super::super::arm::{Reduction::*, reduction};
    if let Some(operation) = reduction(i) {
        return Some(match operation {
            Clear(d) => 0x6f00_e400 | reg(d, 'v')?,
            InsertLow(d, n) => 0x4e04_1c00 | reg(n, 'w')? << 5 | reg(d, 'v')?,
            WidenBytes(d, n) => 0x2f08_a400 | reg(n, 'v')? << 5 | reg(d, 'v')?,
            AddWide(d, n, m) => 0x2e60_1000 | reg(m, 'v')? << 16 | reg(n, 'v')? << 5 | reg(d, 'v')?,
            SumWords(d, n) => 0x4eb1_b800 | reg(n, 'v')? << 5 | reg(d, 's')?,
            ToInt(d, n) => 0x1e26_0000 | reg(n, 's')? << 5 | reg(d, 'w')?,
        });
    }
    let op = i.op.as_str();
    if let Some((op, lanes)) = op.split_once('.') {
        return vector(i, op, lanes, true);
    }
    let args = i.operands();
    if let ("brk", [code]) = (op, args.as_slice()) {
        return Some(0xd420_0000 | unsigned(code, 16)? << 5);
    }
    match (op, args.as_slice()) {
        ("stp", ["x29", "x30", "[sp, #-16]!"]) => return Some(0xa9bf_7bfd),
        ("mov", ["x29", "sp"]) => return Some(0x9100_03fd),
        ("add", [dst, "sp", amount]) if *dst != "sp" => {
            let rd = reg(dst, 'x')?;
            if rd == 31 {
                return None;
            }
            return Some(0x9100_03e0 | unsigned(amount, 12)? << 10 | rd);
        }
        ("ldp" | "stp", ["x29", "x30", address]) => {
            let offset = imm(address.strip_prefix("[sp, ")?.strip_suffix(']')?)?;
            if !offset.is_multiple_of(8) || offset / 8 >= 64 {
                return None;
            }
            return Some(0xa900_7bfd | u32::from(op == "ldp") << 22 | (offset as u32 / 8) << 15);
        }
        ("sub" | "add", ["sp", "sp", amount]) => {
            return Some(0x9100_03ff | u32::from(op == "sub") << 30 | unsigned(amount, 12)? << 10);
        }
        ("ldp", ["x29", "x30", "[sp]", "#16"]) => return Some(0xa8c1_7bfd),
        _ => {}
    }
    let dst = *args.first()?;
    if let Some((_, lanes)) = dst.split_once('.') {
        return vector(i, op, lanes, false);
    }
    if matches!(op, "ldr" | "str" | "ldrb" | "strb" | "ldp" | "stp") {
        return memory(op, &args);
    }
    let kind = dst.chars().next()?;
    let (width, sf, n, k) = match kind {
        'x' => (64, 1 << 31, 1 << 22, 6),
        'w' => (32, 0, 0, 5),
        _ => return None,
    };
    let d = reg(dst, kind)?;
    let rn = |a: &str| reg(a, kind).map(|n| n << 5);
    let rm = |a: &str| reg(a, kind).map(|n| n << 16);
    let field = |signed, src, right, end| {
        let base = if signed { 0x1300_0000 } else { 0x5300_0000 };
        base | n | right << 16 | end << 10 | src << 5 | d
    };
    let opbits = match (op, args.as_slice()) {
        ("mov", [_, rhs]) => binary(op, kind, d, 31, rhs, &[])?,
        ("cmp" | "cmn" | "tst", [_, rhs, extra @ ..]) => binary(op, kind, 31, d, rhs, extra)?,
        ("udiv" | "sdiv", [_, a, b]) => {
            0x1ac0_0800 | u32::from(op == "sdiv") << 10 | rm(b)? | rn(a)? | d
        }
        ("smulh" | "umulh", [_, a, b]) if kind == 'x' => {
            0x9b40_7c00 | u32::from(op == "umulh") << 23 | rm(b)? | rn(a)? | d
        }
        ("mul", [_, a, b]) => 0x1b00_7c00 | rm(b)? | rn(a)? | d,
        ("madd" | "msub", [_, a, b, c]) => {
            0x1b00_0000 | u32::from(op == "msub") << 15 | rm(b)? | reg(c, kind)? << 10 | rn(a)? | d
        }
        ("smull" | "umull", [_, a, b]) if kind == 'x' => {
            0x1b20_7c00
                | u32::from(op == "umull") << 23
                | reg(b, 'w')? << 16
                | reg(a, 'w')? << 5
                | d
        }
        ("csel", [_, a, b, cc]) => 0x1a80_0000 | rm(b)? | condition(cc)? << 12 | rn(a)? | d,
        ("csinc", [_, a, b, cc]) => 0x1a80_0400 | rm(b)? | condition(cc)? << 12 | rn(a)? | d,
        ("cset", [_, cc]) => 0x1a9f_07e0 | (condition(cc)? ^ 1) << 12 | d,
        ("rev", [_, a]) => 0x5ac0_0800 | u32::from(width == 64) << 10 | rn(a)? | d,
        ("cneg", [_, a, cc]) => 0x5a80_0400 | rm(a)? | (condition(cc)? ^ 1) << 12 | rn(a)? | d,
        ("cinc", [_, a, cc]) => 0x1a80_0400 | rm(a)? | (condition(cc)? ^ 1) << 12 | rn(a)? | d,
        ("sxtb" | "uxtb" | "sxth" | "uxth" | "sxtw" | "uxtw", [_, a]) => {
            let end = match op {
                "sxtb" | "uxtb" => 7,
                "sxth" | "uxth" => 15,
                _ if width == 64 => 31,
                _ => return None,
            };
            field(op.starts_with('s'), reg(a, 'w')?, 0, end)
        }
        ("sbfx" | "ubfx", [_, a, start, len]) => {
            let start = unsigned(start, k)?;
            let len = unsigned(len, k + 1)?;
            if len == 0 || start + len > width {
                return None;
            }
            field(op == "sbfx", reg(a, kind)?, start, start + len - 1)
        }
        ("lsl" | "lsr" | "asr" | "ror", [_, a, amount]) if amount.starts_with('#') => {
            let amount = unsigned(amount, k)?;
            let src = reg(a, kind)?;
            match op {
                "lsl" => field(false, src, (width - amount) % width, width - 1 - amount),
                "ror" => 0x1380_0000 | n | rm(a)? | amount << 10 | rn(a)? | d,
                _ => field(op == "asr", src, amount, width - 1),
            }
        }
        ("lsl" | "lsr" | "asr" | "ror", [_, a, amount]) => {
            let shift = match op {
                "lsl" => 0,
                "lsr" => 1,
                "asr" => 2,
                _ => 3,
            };
            0x1ac0_2000 | shift << 10 | rm(amount)? | rn(a)? | d
        }
        (_, [_, a, b, extra @ ..]) => binary(op, kind, d, reg(a, kind)?, b, extra)?,
        _ => return None,
    };
    Some(sf | opbits)
}
