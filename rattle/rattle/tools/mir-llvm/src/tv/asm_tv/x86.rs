//! x86-64 SysV, LLVM Intel syntax. AL and AX update only their low bits,
//! whereas a 32-bit destination also clears the high half of its register.
use super::*;

// The independent decoder permits these byte registers only in the
// absence of a REX prefix. BH is part of callee-saved RBX, which this
// leaf ABI deliberately does not allow a function to clobber.
fn high_byte(s: &str) -> Option<&'static str> {
    match s {
        "ah" => Some("rax"),
        "ch" => Some("rcx"),
        "dh" => Some("rdx"),
        _ => None,
    }
}

fn reg(s: &str) -> Result<(&'static str, u32)> {
    if let Some(parent) = high_byte(s) {
        return Ok((parent, 8));
    }
    const GPRS: [[&str; 4]; 9] = [
        ["rax", "eax", "ax", "al"],
        ["rcx", "ecx", "cx", "cl"],
        ["rdx", "edx", "dx", "dl"],
        ["rdi", "edi", "di", "dil"],
        ["rsi", "esi", "si", "sil"],
        ["r8", "r8d", "r8w", "r8b"],
        ["r9", "r9d", "r9w", "r9b"],
        ["r10", "r10d", "r10w", "r10b"],
        ["r11", "r11d", "r11w", "r11b"],
    ];
    for aliases in GPRS {
        if let Some(i) = aliases.iter().position(|name| *name == s) {
            return Ok((aliases[0], 64 >> i));
        }
    }
    Err(format!("unsupported register {s}"))
}

fn mem(s: &str) -> Option<(u32, &str)> {
    let (size, addr) = s.split_once(" ptr ")?;
    let bits = match size {
        "byte" => 8,
        "word" => 16,
        "dword" => 32,
        "qword" => 64,
        _ => return None,
    };
    Some((bits, addr))
}

fn width(s: &str) -> Result<u32> {
    if let Some((bits, _)) = mem(s) {
        Ok(bits)
    } else {
        reg(s).map(|(_, bits)| bits)
    }
}

impl Machine {
    fn address(&self, s: &str) -> Result<Bv> {
        let expr = s
            .strip_prefix('[')
            .and_then(|x| x.strip_suffix(']'))
            .ok_or("invalid address")?;
        let mut addr = lit(64, 0);
        let mut subtract = false;
        for term in expr.split_whitespace() {
            match term {
                "+" => {
                    subtract = false;
                    continue;
                }
                "-" => {
                    subtract = true;
                    continue;
                }
                _ => (),
            }
            let (scale, base) = match term.split_once('*') {
                Some((n, r)) => (number(n)?, r),
                None => (1, term),
            };
            let x = if let Ok(n) = number(base) {
                lit(64, n)
            } else {
                let (r, bits) = reg(base)?;
                if bits != 64 {
                    return Err("address size override".into());
                }
                self.read(r, 64)?
            };
            let x = if scale == 1 {
                x
            } else {
                x.mul(&lit(64, scale))
            };
            addr = if subtract { addr.sub(&x) } else { addr.add(&x) };
        }
        Ok(addr)
    }

    fn private_offset(&self, addr: &str) -> Result<Option<(u64, Option<Bv>)>> {
        let Some(inside) = addr.strip_prefix('[').and_then(|s| s.strip_suffix(']')) else {
            return Err("invalid x86 memory operand".into());
        };
        let mut fields = inside.split(" + ");
        if fields.next() != Some("rsp") {
            return Ok(None);
        }
        let mut offset = None;
        let mut index = None;
        for part in fields {
            if offset.is_some() {
                return Err("extra x86 stack operand".into());
            }
            if let Ok(n) = number(part) {
                offset = Some(n);
            } else {
                let (r, bits) = reg(part)?;
                if bits != 64 || index.is_some() {
                    return Err("unsupported x86 stack index".into());
                }
                index = Some(self.read(r, 64)?);
            }
        }
        Ok(Some((offset.unwrap_or(0), index)))
    }

    fn operand(&mut self, ctx: &Context<'_>, s: &str, bits: u32) -> Result<Bv> {
        if let Ok(v) = number(s) {
            return Ok(lit(bits, v));
        }
        if width(s)? != bits {
            return Err(format!("unexpected {bits}-bit operand {s}"));
        }
        if let Some((_, addr)) = mem(s) {
            if bits == 8
                && let Some((base, index)) = self.private_offset(addr)?
            {
                return self.load_byte(base, index);
            }
            return Ok(self.load(ctx, &self.address(addr)?, bits));
        }
        if let Some(parent) = high_byte(s) {
            return Ok(self.read(parent, 16)?.extract(15, 8));
        }
        self.read(reg(s)?.0, bits)
    }

    fn put(&mut self, ctx: &Context<'_>, dst: &str, v: Bv) -> Result<()> {
        if width(dst)? != v.bits() {
            return Err(format!("wrong width for {dst}"));
        }
        if let Some((_, addr)) = mem(dst) {
            if v.bits() == 8
                && let Some((off, None)) = self.private_offset(addr)?
            {
                return self.save_byte(off, v);
            }
            self.store(ctx, &self.address(addr)?, &v);
            return Ok(());
        }
        let (name, bits) = reg(dst)?;
        let value = if bits >= 32 {
            v.zext(64)
        } else {
            // SETcc and byte/word moves often define AL before any full
            // write to RAX. Retain arbitrary incoming bits in the rest of
            // the register. A wider observation must prove independence.
            let prior = self
                .regs
                .get(name)
                .cloned()
                .unwrap_or_else(|| Bv::var(64, &format!("asm_in_{name}")));
            // A loop may keep only the low 32 bits live. A partial write
            // preserves the known prefix and cannot define the high half.
            let low = if high_byte(dst).is_some() {
                if prior.bits() < 8 {
                    return Err("missing low byte for high register write".into());
                }
                v.concat(&prior.trunc(8))
            } else {
                v
            };
            if prior.bits() > low.bits() {
                prior.extract(prior.bits() - 1, low.bits()).concat(&low)
            } else {
                low
            }
        };
        self.write(name, value);
        Ok(())
    }

    fn sse(&mut self, ctx: &Context<'_>, i: &Insn, dst: &str, src: &str) -> Result<Flow> {
        let xmm = |r: &str| {
            r.strip_prefix("xmm")
                .and_then(|s| s.parse::<u8>().ok())
                .is_some_and(|n| n < 16)
        };
        let op = i.op.as_str();
        if !matches!(op, "movq" | "movdqa" | "movdqu") {
            if !xmm(dst) || !xmm(src) {
                return Err("expected XMM operands".into());
            }
            let value = lanes(op, 16, &self.read(dst, 128)?, &self.read(src, 128)?)?;
            self.write(dst, value);
            return Ok(Flow::Continue);
        }
        let bits = if op == "movq" { 64 } else { 128 };
        let address = |m: &Machine, s: &str| -> Result<Bv> {
            let prefix = if bits == 64 {
                "qword ptr "
            } else {
                "xmmword ptr "
            };
            if op == "movdqa" {
                return Err("unproved aligned memory operation".into());
            }
            m.address(s.strip_prefix(prefix).ok_or("invalid SIMD operand size")?)
        };
        let x = if let Some(value) = i.vector {
            Bv::lit(128, value)
        } else if xmm(src) {
            self.read(src, bits)?
        } else if xmm(dst) {
            let at = address(self, src)?;
            self.load(ctx, &at, bits)
        } else {
            return Err("expected XMM transfer".into());
        };
        if xmm(dst) {
            self.write(dst, x.zext(128));
        } else {
            self.store(ctx, &address(self, dst)?, &x);
        }
        Ok(Flow::Continue)
    }

    // The low-word form is sufficient only after establishing that the
    // high word is the proper extension of the low one. On that domain the
    // sole quotient overflows are MIN / -1 (signed) and division by zero.
    fn divide(&mut self, ctx: &Context<'_>, operand: &str, signed: bool) -> Result<Flow> {
        let bits = width(operand)?;
        if !matches!(bits, 32 | 64) {
            return Err("unsupported narrow x86 division".into());
        }
        let a = self.read("rax", bits)?;
        let high = self.read("rdx", bits)?;
        let b = self.operand(ctx, operand, bits)?;
        let zero = lit(bits, 0);
        self.state.require(&b.ne(&zero));
        let (q, r) = if signed {
            self.state.require(&high.eqv(&sign(&a).sext(bits)));
            self.state.require(
                &a.ne(&lit(bits, 1 << (bits - 1)))
                    .or(&b.ne(&lit(bits, u64::MAX))),
            );
            (a.sdiv(&b), a.srem(&b))
        } else {
            self.state.require(&high.eqv(&zero));
            (a.udiv(&b), a.urem(&b))
        };
        self.write("rax", q.zext(64));
        self.write("rdx", r.zext(64));
        self.flags = Flags::default();
        Ok(Flow::Continue)
    }

    pub(super) fn x86(&mut self, ctx: &Context<'_>, i: &Insn) -> Result<Flow> {
        let args = i.operands();
        let op = i.op.as_str();
        let (dst, v) = match (op, args.as_slice()) {
            (
                "movq" | "movdqa" | "movdqu" | "paddb" | "pminub" | "pmaxub" | "pcmpeqb" | "pand"
                | "pandn",
                [dst, src],
            ) => return self.sse(ctx, i, dst, src),
            ("nop", _) => return Ok(Flow::Continue),
            ("sub" | "add", ["rsp", amount]) => {
                self.adjust_stack(op, amount, 8)?;
                // The arithmetic flags depend on the caller's stack
                // address. Refuse a subsequent use without a fresh set.
                self.flags = Flags::default();
                return Ok(Flow::Continue);
            }
            ("push", [src]) if matches!(self.save, Save::Empty) && reg(src)?.1 == 64 => {
                let value = self
                    .regs
                    .get(*src)
                    .cloned()
                    .unwrap_or_else(|| Bv::var(64, &format!("asm_in_{src}")));
                self.save = Save::X86(value);
                return Ok(Flow::Continue);
            }
            ("pop", [dst]) if reg(dst)?.1 == 64 => {
                let Save::X86(saved) = std::mem::take(&mut self.save) else {
                    return Err("pop without a private save".into());
                };
                (*dst, saved)
            }
            ("cdq" | "cqo", []) => {
                let bits = if op == "cqo" { 64 } else { 32 };
                let x = self.read("rax", bits)?;
                self.write("rdx", sign(&x).sext(bits).zext(64));
                return Ok(Flow::Continue);
            }
            ("div" | "idiv", [src]) => return self.divide(ctx, src, op == "idiv"),
            ("mul" | "imul", [src]) => {
                let bits = width(src)?;
                // Either input may alias either output. Finish both reads
                // (including an effective address) before writing AX or DX:AX.
                let signed = op == "imul";
                let wide = if signed { (bits * 2).max(32) } else { bits * 2 };
                let a = extend(&self.read("rax", bits)?, wide, signed);
                let b = extend(&self.operand(ctx, src, bits)?, wide, signed);
                let product = a.mul(&b);
                let low = product.trunc(bits);
                let high = product.extract(bits * 2 - 1, bits);
                let carry = if signed {
                    product.ne(&low.sext(wide))
                } else {
                    high.ne(&lit(bits, 0))
                };
                // Byte multiply defines AX alone. Word multiply preserves
                // both parent registers above bit 15.
                match bits {
                    8 => self.put(ctx, "ax", product.trunc(16))?,
                    16 => {
                        self.put(ctx, "ax", low)?;
                        self.put(ctx, "dx", high)?;
                    }
                    32 | 64 => {
                        self.write("rax", low.zext(64));
                        self.write("rdx", high.zext(64));
                    }
                    _ => return Err("unsupported x86 multiply width".into()),
                }
                self.flags = Flags {
                    c: Some(carry.clone()),
                    v: Some(carry),
                    ..Flags::default()
                };
                return Ok(Flow::Continue);
            }
            ("bswap", [dst]) => (*dst, self.operand(ctx, dst, width(dst)?)?.swap_bytes()),
            ("neg" | "not", [dst]) => {
                let x = self.operand(ctx, dst, width(dst)?)?;
                if op == "not" {
                    (*dst, x.not())
                } else {
                    let v = x.neg();
                    self.flags = Flags::arith(&lit(x.bits(), 0), &x, &v, true, ctx.target);
                    (*dst, v)
                }
            }
            ("ret", []) => return Ok(Flow::Return),
            ("jmp", [to]) => return Ok(Flow::Jump(branch(to)?)),
            (j, [to]) if j.starts_with('j') => {
                return Ok(Flow::Branch(self.flags.condition(&j[1..])?, branch(to)?));
            }
            ("mov" | "movabs", [dst, src]) => (*dst, self.operand(ctx, src, width(dst)?)?),
            ("movsx" | "movsxd" | "movzx", [dst, src]) => {
                let x = self.operand(ctx, src, width(src)?)?;
                (*dst, extend(&x, width(dst)?, op != "movzx"))
            }
            ("lea", [dst, addr]) => (*dst, self.address(addr)?.trunc(width(dst)?)),
            ("imul", [dst, lhs, rhs]) | ("imul", [dst @ lhs, rhs]) => {
                let bits = width(dst)?;
                let a = self.operand(ctx, lhs, bits)?;
                let b = self.operand(ctx, rhs, bits)?;
                // The two- and three-operand forms set CF and OF when the
                // signed full product is not the sign extension of the low
                // half. No other arithmetic flag is defined by IMUL.
                let value = a.mul(&b);
                let wide = bits * 2;
                let full = a.sext(wide).mul(&b.sext(wide));
                let overflow = if bits == 64 {
                    // A 128-bit result fits when its high word consists
                    // entirely of copies of the truncated result's sign.
                    full.extract(127, 64).ne(&sign(&value).sext(64))
                } else {
                    full.ne(&full.trunc(bits).sext(wide))
                };
                self.flags = Flags {
                    c: Some(overflow.clone()),
                    v: Some(overflow),
                    ..Flags::default()
                };
                (*dst, value)
            }
            ("cmp" | "test", [lhs, rhs]) => {
                let bits = width(lhs)?;
                let a = self.operand(ctx, lhs, bits)?;
                let b = self.operand(ctx, rhs, bits)?;
                self.flags = if op == "cmp" {
                    Flags::arith(&a, &b, &a.sub(&b), true, ctx.target)
                } else {
                    Flags::logic(&a.and(&b))
                };
                return Ok(Flow::Continue);
            }
            ("bt", [lhs, rhs]) => {
                let bits = reg(lhs)?.1;
                let a = self.operand(ctx, lhs, bits)?;
                let b = self
                    .operand(ctx, rhs, bits)?
                    .and(&lit(bits, (bits - 1).into()));
                self.flags = Flags {
                    c: Some(a.lshr(&b).trunc(1)),
                    z: self.flags.z.clone(),
                    ..Flags::default()
                };
                return Ok(Flow::Continue);
            }
            ("xor" | "sub", [a, b]) if a == b && reg(a).is_ok() => {
                let zero = lit(width(a)?, 0);
                self.flags = Flags::logic(&zero);
                (*a, zero)
            }
            ("add" | "sub" | "and" | "or" | "xor" | "adc" | "sbb", [dst, rhs]) => {
                let bits = width(dst)?;
                let a = self.operand(ctx, dst, bits)?;
                let b = self.operand(ctx, rhs, bits)?;
                let value = match op {
                    "add" => a.add(&b),
                    "sub" => a.sub(&b),
                    "and" => a.and(&b),
                    "or" => a.or(&b),
                    "xor" => a.xor(&b),
                    "adc" => a.add(&b).add(&self.flags.condition("c")?.zext(bits)),
                    _ => a.sub(&b).sub(&self.flags.condition("c")?.zext(bits)),
                };
                self.flags = match op {
                    "add" | "sub" => Flags::arith(&a, &b, &value, op == "sub", ctx.target),
                    "adc" | "sbb" => Flags::result(&value),
                    _ => Flags::logic(&value),
                };
                (*dst, value)
            }
            ("inc" | "dec", [dst]) => {
                let a = self.operand(ctx, dst, width(dst)?)?;
                let one = lit(a.bits(), 1);
                let value = if op == "inc" {
                    a.add(&one)
                } else {
                    a.sub(&one)
                };
                self.flags = Flags {
                    c: self.flags.c.clone(),
                    ..Flags::arith(&a, &one, &value, op == "dec", ctx.target)
                };
                (*dst, value)
            }
            ("shl" | "shr" | "sar" | "rol" | "ror", [dst, extra @ ..]) => {
                let bits = width(dst)?;
                let a = self.operand(ctx, dst, bits)?;
                let mask = if bits == 64 { 63 } else { 31 };
                let shift = match extra {
                    [] => lit(bits, 1),
                    ["cl"] => self.read("rcx", 8)?.zext(bits).and(&lit(bits, mask)),
                    [k] => lit(bits, number(k)? & mask),
                    _ => return Err("invalid shift".into()),
                };
                let value = match op {
                    "shl" => a.shl(&shift),
                    "shr" => a.lshr(&shift),
                    "sar" => a.ashr(&shift),
                    _ if let Some(k) = shift.constant() => {
                        let k = k as u64;
                        rotate_right(&a, if op == "rol" { k.wrapping_neg() } else { k })
                    }
                    _ => {
                        let k = shift.and(&lit(bits, (bits - 1).into()));
                        let rest = lit(bits, bits.into()).sub(&k);
                        let (right, left) = if op == "rol" { (rest, k) } else { (k, rest) };
                        a.lshr(&right).or(&a.shl(&left))
                    }
                };
                // The masked count can be zero. A shift then leaves all
                // flags unchanged. Rotates preserve SF and ZF. Refuse
                // consumers of unmodeled OF and CF, including after CL.
                self.flags = match shift.constant() {
                    Some(0) => self.flags.clone(),
                    _ if matches!(op, "ror" | "rol") => Flags {
                        z: self.flags.z.clone(),
                        n: self.flags.n.clone(),
                        ..Flags::default()
                    },
                    Some(_) => Flags::result(&value),
                    None => {
                        let zero = shift.eqv(&lit(bits, 0));
                        let changed = Flags::result(&value);
                        Flags {
                            z: self
                                .flags
                                .z
                                .as_ref()
                                .zip(changed.z)
                                .map(|(old, new)| zero.ite(old, &new)),
                            n: self
                                .flags
                                .n
                                .as_ref()
                                .zip(changed.n)
                                .map(|(old, new)| zero.ite(old, &new)),
                            ..Flags::default()
                        }
                    }
                };
                (*dst, value)
            }
            (set, [dst]) if set.starts_with("set") => {
                (*dst, self.flags.condition(&set[3..])?.zext(8))
            }
            (cmov, [dst, src]) if cmov.starts_with("cmov") => {
                let bits = reg(dst)?.1;
                let old = self.operand(ctx, dst, bits)?;
                // CMOVcc loads a memory source even if the condition is false.
                let new = self.operand(ctx, src, bits)?;
                (*dst, self.flags.condition(&cmov[4..])?.ite(&new, &old))
            }
            _ => return Err(format!("unsupported {i:?}")),
        };
        self.put(ctx, dst, v)?;
        Ok(Flow::Continue)
    }
}
