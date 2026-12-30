//! AArch64 scalar and integer Advanced SIMD. Only integer volatile registers
//! and ABI volatile SIMD registers are writable. No implicit stack or calls.
use super::*;

// Darwin prints the arrangement on the instruction. ELF prints it on
// the registers. Accept only the exact shapes the encoder can bind.
pub(super) enum Reduction<'a> {
    Clear(&'a str),
    InsertLow(&'a str, &'a str),
    WidenBytes(&'a str, &'a str),
    AddWide(&'a str, &'a str, &'a str),
    SumWords(&'a str, &'a str),
    ToInt(&'a str, &'a str),
}

pub(super) fn reduction(i: &Insn) -> Option<Reduction<'_>> {
    use Reduction::*;
    Some(match (i.op.as_str(), i.operands().as_slice()) {
        ("movi.2d", [d, imm]) if number(imm).ok()? == 0 => Clear(d),
        ("movi", [d, imm]) if number(imm).ok()? == 0 => Clear(d.strip_suffix(".2d")?),
        ("mov.s", [d, n]) => InsertLow(d.strip_suffix("[0]")?, n),
        ("mov", [d, n]) => InsertLow(d.strip_suffix(".s[0]")?, n),
        ("ushll.8h", [d, n, imm]) if number(imm).ok()? == 0 => WidenBytes(d, n),
        ("ushll", [d, n, imm]) if number(imm).ok()? == 0 => {
            WidenBytes(d.strip_suffix(".8h")?, n.strip_suffix(".8b")?)
        }
        ("uaddw.4s", [d, n, m]) => AddWide(d, n, m),
        ("uaddw", [d, n, m]) => AddWide(
            d.strip_suffix(".4s")?,
            n.strip_suffix(".4s")?,
            m.strip_suffix(".4h")?,
        ),
        ("addv.4s", [d, n]) => SumWords(d, n),
        ("addv", [d, n]) => SumWords(d, n.strip_suffix(".4s")?),
        ("fmov", [d, n]) => ToInt(d, n),
        _ => return None,
    })
}

fn reg(r: &str) -> Result<(String, u32)> {
    let (kind, index) = r.split_at_checked(1).ok_or("empty register")?;
    let (prefix, bits) = match kind {
        "w" => ("x", 32),
        "x" => ("x", 64),
        "s" => ("v", 32),
        "d" => ("v", 64),
        "v" | "q" => ("v", 128),
        _ => return Err(format!("unsupported register {r}")),
    };
    if prefix == "x" && index == "zr" {
        return Ok(("xzr".into(), bits));
    }
    let n = index
        .parse::<u8>()
        .map_err(|_| format!("invalid register {r}"))?;
    if (prefix == "x" && n > 17) || (prefix == "v" && !matches!(n,0..=7|16..=31)) {
        return Err(format!("nonvolatile/reserved register {r}"));
    }
    Ok((format!("{prefix}{n}"), bits))
}

pub(super) fn splat(bytes: u32, value: u64) -> Result<Bv> {
    if value > 255 || !matches!(bytes, 8 | 16) {
        return Err("bad byte splat".into());
    }
    Ok(Bv::lit(bytes * 8, (u128::MAX / 255) * u128::from(value)).zext(128))
}

fn shifted(x: &Bv, extra: &[&str]) -> Result<Bv> {
    let [shift] = extra else {
        return if extra.is_empty() {
            Ok(x.clone())
        } else {
            Err("extra operands".into())
        };
    };
    let (kind, k) = shift.split_once(' ').ok_or("expected shift")?;
    let k = number(k)?;
    if k >= u64::from(x.bits()) {
        return Err("invalid shift width".into());
    }
    let rhs = lit(x.bits(), k);
    Ok(match kind {
        "lsl" => x.shl(&rhs),
        "lsr" => x.lshr(&rhs),
        "asr" => x.ashr(&rhs),
        "ror" => rotate_right(x, k),
        _ => return Err(format!("unsupported register shift {kind}")),
    })
}

impl Machine {
    fn arm_read(&self, r: &str) -> Result<Bv> {
        let (name, bits) = reg(r)?;
        if name == "xzr" {
            Ok(lit(bits, 0))
        } else {
            self.read(&name, bits)
        }
    }

    fn arm_operand(&self, s: &str, bits: u32) -> Result<Bv> {
        if s.starts_with('#') {
            return Ok(lit(bits, number(s)?));
        }
        let x = self.arm_read(s)?;
        if x.bits() != bits {
            return Err(format!("unexpected {bits}-bit operand {s}"));
        }
        Ok(x)
    }

    fn arm_rhs(&self, src: &str, bits: u32, extra: &[&str]) -> Result<Bv> {
        let width = match extra {
            ["sxtb" | "uxtb"] => 8,
            ["sxth" | "uxth"] => 16,
            ["sxtw" | "uxtw"] if bits == 64 => 32,
            _ => return shifted(&self.arm_operand(src, bits)?, extra),
        };
        let word = self.arm_operand(src, 32)?;
        Ok(extend(&word.trunc(width), bits, extra[0].starts_with('s')))
    }

    fn arm_put(&mut self, dst: &str, x: Bv) -> Result<()> {
        let (name, bits) = reg(dst)?;
        if x.bits() != bits {
            return Err(format!("wrong width for {dst}"));
        }
        if name != "xzr" {
            let width = if name.starts_with('v') { 128 } else { 64 };
            self.write(&name, x.zext(width));
        }
        Ok(())
    }

    fn reduce(&mut self, operation: Reduction<'_>) -> Result<Flow> {
        use Reduction::*;
        let lane = |x: &Bv, bits: u32, i: u32| x.extract((i + 1) * bits - 1, i * bits);
        let (dst, result) = match operation {
            Clear(d) => (d, Bv::lit(128, 0)),
            InsertLow(d, n) => {
                let high = self.arm_operand(d, 128)?.extract(127, 32);
                (d, high.concat(&self.arm_operand(n, 32)?))
            }
            WidenBytes(d, n) => {
                let x = self.arm_operand(n, 128)?;
                let wide = |i| lane(&x, 8, i).zext(16);
                (d, (1..8).fold(wide(0), |lo, i| wide(i).concat(&lo)))
            }
            AddWide(d, n, m) => {
                let a = self.arm_operand(n, 128)?;
                let b = self.arm_operand(m, 128)?;
                let sum = |i| lane(&a, 32, i).add(&lane(&b, 16, i).zext(32));
                (d, (1..4).fold(sum(0), |lo, i| sum(i).concat(&lo)))
            }
            SumWords(d, n) => {
                let x = self.arm_operand(n, 128)?;
                let total = (1..4).fold(lane(&x, 32, 0), |sum, i| sum.add(&lane(&x, 32, i)));
                (d, total)
            }
            ToInt(d, n) => (d, self.arm_operand(n, 32)?),
        };
        self.arm_put(dst, result)?;
        Ok(Flow::Continue)
    }

    fn neon(&mut self, op: &str, bytes: u32, args: &[&str]) -> Result<Flow> {
        let v = match (op, args) {
            ("movi", [_, imm]) => splat(bytes, number(imm)?)?,
            (_, [_, a, b]) => lanes(
                op,
                bytes,
                &self.arm_operand(a, 128)?,
                &self.arm_operand(b, 128)?,
            )?,
            _ => return Err("invalid NEON operands".into()),
        };
        self.arm_put(args[0], v)?;
        Ok(Flow::Continue)
    }

    fn arm_memory(&mut self, ctx: &Context<'_>, op: &str, args: &[&str]) -> Result<Flow> {
        let pair = matches!(op, "ldp" | "stp");
        let (regs, tail) = args
            .split_at_checked(if pair { 2 } else { 1 })
            .ok_or("invalid pair")?;
        let (address, post) = tail.split_first().ok_or("missing memory operand")?;
        let inner = address
            .strip_prefix('[')
            .and_then(|s| s.strip_suffix(']'))
            .ok_or("unsupported addressing")?;
        let fields = inner.split(',').map(str::trim).collect::<Vec<_>>();
        let [base, offset @ ..] = fields.as_slice() else {
            return Err("missing base".into());
        };
        let local = if *base == "sp" {
            Some(0)
        } else {
            self.stack_bases.get(*base).copied()
        };
        if let Some(start) = local {
            if !post.is_empty() {
                return Err("private stack writeback".into());
            }
            let (off, index) = match offset {
                [] => (start, None),
                [k] if k.starts_with('#') => (
                    start
                        .checked_add(number(k)?)
                        .ok_or("stack offset overflow")?,
                    None,
                ),
                [r] => (start, Some(self.arm_operand(r, 64)?)),
                _ => return Err("unsupported private offset".into()),
            };
            match (op, regs) {
                ("strb", [r]) if index.is_none() => {
                    self.save_byte(off, self.arm_read(r)?.trunc(8))?
                }
                ("ldrb", [r]) => {
                    let value = self.load_byte(off, index)?;
                    self.arm_put(r, value.zext(32))?;
                }
                _ => return Err("unsupported private stack instruction".into()),
            }
            return Ok(Flow::Continue);
        }
        let base_value = self.arm_operand(base, 64)?;
        let mut addr = match offset {
            [] => base_value.clone(),
            [index] if post.is_empty() => base_value.add(&self.arm_operand(index, 64)?),
            _ => return Err("unsupported indexed address".into()),
        };
        // LDP with the same architectural destination twice is
        // constrained unpredictable. STP may read one value twice.
        // Compare register identities even if the printed names differ.
        if op == "ldp" && reg(regs[0])?.0 == reg(regs[1])?.0 {
            return Err("overlapping pair".into());
        }
        for r in regs {
            if !post.is_empty() && reg(r)?.0 == reg(base)?.0 {
                return Err("overlap on writeback".into());
            }
            let width = reg(r)?.1;
            let bits = if op.ends_with('b') { 8 } else { width };
            if op.starts_with("ld") {
                let v = self.load(ctx, &addr, bits);
                self.arm_put(r, v.zext(width))?;
            } else {
                self.store(ctx, &addr, &self.arm_read(r)?.trunc(bits));
            }
            addr = addr.add(&lit(64, (bits / 8).into()));
        }
        match post {
            [] => (),
            [inc] if inc.starts_with('#') => {
                self.arm_put(base, base_value.add(&lit(64, number(inc)?)))?
            }
            _ => return Err("unsupported writeback mode".into()),
        }
        Ok(Flow::Continue)
    }

    pub(super) fn arm(&mut self, ctx: &Context<'_>, i: &Insn) -> Result<Flow> {
        if let Some(op) = reduction(i) {
            return self.reduce(op);
        }
        let args = i.operands();
        let op = i.op.as_str();
        if let Some((kind, suffix)) = op.split_once('.')
            && matches!(suffix, "8b" | "16b")
        {
            return self.neon(kind, if suffix == "8b" { 8 } else { 16 }, &args);
        }
        if let Some(dst) = args.first()
            && let Some((_, suffix)) = dst.split_once('.')
            && matches!(suffix, "8b" | "16b")
        {
            let args = args
                .iter()
                .map(|s| s.split('.').next().unwrap_or(""))
                .collect::<Vec<_>>();
            return self.neon(op, if suffix == "8b" { 8 } else { 16 }, &args);
        }
        match (op, args.as_slice()) {
            ("ret", []) => return Ok(Flow::Return),
            ("add" | "sub", ["sp", "sp", amount]) => self.adjust_stack(op, amount, 16)?,
            ("stp", ["x29", "x30", "[sp, #-16]!"]) if matches!(self.save, Save::Empty) => {
                self.save = Save::ArmPair(0);
            }
            ("mov", ["x29", "sp"]) if matches!(self.save, Save::ArmPair(0)) => {
                self.save = Save::ArmFrame(0);
            }
            ("ldp", ["x29", "x30", "[sp]", "#16"])
                if matches!(self.save, Save::ArmPair(0) | Save::ArmFrame(0)) =>
            {
                self.save = Save::Empty;
            }
            // The Darwin prologue can reserve a frame, then save the
            // caller's FP and LR at the high end of that exact frame.
            ("stp" | "ldp", ["x29", "x30", address]) => {
                let offset = address
                    .strip_prefix("[sp, #")
                    .and_then(|s| s.strip_suffix(']'))
                    .ok_or("unsupported frame address")?;
                let bytes = number(offset)?.checked_add(16).ok_or("oversized frame")?;
                self.save = match (op, &self.save) {
                    ("stp", Save::Reserved(n))
                        if *n == bytes
                            && self.stack_bytes.range((bytes - 16)..).next().is_none() =>
                    {
                        Save::ArmPair(bytes)
                    }
                    ("ldp", Save::ArmPair(n) | Save::ArmFrame(n)) if *n == bytes => {
                        Save::Reserved(bytes)
                    }
                    _ => return Err("unmatched A64 frame record".into()),
                };
            }
            ("add", ["x29", "sp", amount]) => {
                let Save::ArmPair(bytes) = self.save else {
                    return Err("missing A64 frame record".into());
                };
                if number(amount)?.checked_add(16) != Some(bytes) {
                    return Err("wrong A64 frame pointer".into());
                }
                self.save = Save::ArmFrame(bytes);
            }
            ("add", [dst, "sp", amount]) => {
                let (name, bits) = reg(dst)?;
                let offset = number(amount)?;
                if bits != 64
                    || !name.starts_with('x')
                    || name == "xzr"
                    || offset >= self.private_size()?
                {
                    return Err("invalid A64 private base".into());
                }
                self.regs.remove(&name);
                self.stack_bases.insert(name, offset);
            }
            ("udiv" | "sdiv", [dst, lhs, rhs]) => {
                let bits = reg(dst)?.1;
                let a = self.arm_operand(lhs, bits)?;
                let b = self.arm_operand(rhs, bits)?;
                let zero = lit(bits, 0);
                // A64 returns zero for a zero divisor, unlike SMT-LIB.
                let q = if op == "udiv" { a.udiv(&b) } else { a.sdiv(&b) };
                self.arm_put(dst, b.eqv(&zero).ite(&zero, &q))?;
            }
            ("nop", []) => (),
            ("b", [to]) => return Ok(Flow::Jump(branch(to)?)),
            (b, [to]) if b.starts_with("b.") => {
                return Ok(Flow::Branch(self.flags.condition(&b[2..])?, branch(to)?));
            }
            ("cbz" | "cbnz", [r, to]) => {
                let x = self.arm_read(r)?;
                let zero = x.eqv(&lit(x.bits(), 0));
                return Ok(Flow::Branch(
                    if op == "cbz" { zero } else { zero.not() },
                    branch(to)?,
                ));
            }
            ("tbz" | "tbnz", [r, bit, to]) => {
                let x = self.arm_read(r)?;
                let bit = u32::try_from(number(bit)?).map_err(|_| "bad test bit")?;
                if bit >= x.bits() {
                    return Err("test bit outside register".into());
                }
                let set = x.extract(bit, bit);
                return Ok(Flow::Branch(
                    if op == "tbz" { set.not() } else { set },
                    branch(to)?,
                ));
            }
            ("sxtb" | "uxtb" | "sxth" | "uxth" | "sxtw" | "uxtw", [dst, src]) => {
                let bits = match op {
                    "sxtb" | "uxtb" => 8,
                    "sxth" | "uxth" => 16,
                    _ => 32,
                };
                let input = self.arm_operand(src, 32)?.trunc(bits);
                self.arm_put(dst, extend(&input, reg(dst)?.1, op.starts_with('s')))?;
            }
            ("mov", [dst, src]) => self.arm_put(dst, self.arm_operand(src, reg(dst)?.1)?)?,
            ("movk", [dst, imm, extra @ ..]) => {
                let old = self.arm_read(dst)?;
                let bits = old.bits();
                let shift = match extra {
                    [] => 0,
                    [s] => number(s.strip_prefix("lsl ").ok_or("invalid MOVK shift")?)?,
                    _ => return Err("invalid MOVK operands".into()),
                };
                if shift >= u64::from(bits) || shift % 16 != 0 {
                    return Err("invalid MOVK shift".into());
                }
                let mask = 0xffff_u64 << shift;
                let v = (number(imm)? << shift) & mask;
                let value = if let Some(n) = old.constant() {
                    lit(bits, (n as u64 & !mask) | v)
                } else {
                    old.and(&lit(bits, !mask)).or(&lit(bits, v))
                };
                self.arm_put(dst, value)?;
            }
            ("ubfx" | "sbfx", [dst, src, start, len]) => {
                let x = self.arm_read(src)?;
                let (start, len) = (number(start)?, number(len)?);
                if start >= x.bits().into() || len == 0 || len > u64::from(x.bits()) - start {
                    return Err("invalid bitfield".into());
                }
                let field = x.extract((start + len - 1) as u32, start as u32);
                self.arm_put(dst, extend(&field, reg(dst)?.1, op == "sbfx"))?;
            }
            ("cmp" | "cmn" | "tst", [lhs, rhs, extra @ ..]) => {
                let a = self.arm_read(lhs)?;
                let b = self.arm_rhs(rhs, a.bits(), extra)?;
                self.flags = match op {
                    "tst" => Flags::logic(&a.and(&b)),
                    "cmp" => Flags::arith(&a, &b, &a.sub(&b), true, ctx.target),
                    _ => Flags::arith(&a, &b, &a.add(&b), false, ctx.target),
                };
            }
            (
                "add" | "adds" | "sub" | "subs" | "and" | "orr" | "eor" | "mul",
                [dst, lhs, rhs, extra @ ..],
            ) => {
                let bits = reg(dst)?.1;
                let a = self.arm_operand(lhs, bits)?;
                let b = self.arm_rhs(rhs, bits, extra)?;
                let v = match op {
                    "add" | "adds" => a.add(&b),
                    "sub" | "subs" => a.sub(&b),
                    "and" => a.and(&b),
                    "orr" => a.or(&b),
                    "eor" => a.xor(&b),
                    _ => a.mul(&b),
                };
                if matches!(op, "adds" | "subs") {
                    self.flags = Flags::arith(&a, &b, &v, op == "subs", ctx.target);
                }
                self.arm_put(dst, v)?;
            }
            ("smulh" | "umulh", [dst, lhs, rhs]) => {
                let signed = op == "smulh";
                let a = extend(&self.arm_operand(lhs, 64)?, 128, signed);
                let b = extend(&self.arm_operand(rhs, 64)?, 128, signed);
                self.arm_put(dst, a.mul(&b).extract(127, 64))?;
            }
            ("smull" | "umull", [dst, lhs, rhs]) => {
                let src = |r| {
                    self.arm_operand(r, 32)
                        .map(|x| extend(&x, 64, op == "smull"))
                };
                self.arm_put(dst, src(lhs)?.mul(&src(rhs)?))?;
            }
            ("madd" | "msub", [dst, a, b, c]) => {
                let bits = reg(dst)?.1;
                let prod = self.arm_operand(a, bits)?.mul(&self.arm_operand(b, bits)?);
                let add = self.arm_operand(c, bits)?;
                self.arm_put(
                    dst,
                    if op == "madd" {
                        add.add(&prod)
                    } else {
                        add.sub(&prod)
                    },
                )?;
            }
            ("lsl" | "lsr" | "asr" | "ror", [dst, src, amount]) => {
                let x = self.arm_read(src)?;
                let bits = x.bits();
                let mask = u64::from(bits - 1);
                let k = if amount.starts_with('#') {
                    lit(bits, number(amount)? & mask)
                } else {
                    self.arm_operand(amount, bits)?.and(&lit(bits, mask))
                };
                let y = match op {
                    "lsl" => x.shl(&k),
                    "lsr" => x.lshr(&k),
                    "asr" => x.ashr(&k),
                    _ if amount.starts_with('#') => rotate_right(&x, number(amount)?),
                    _ => x.lshr(&k).or(&x.shl(&lit(bits, u64::from(bits)).sub(&k))),
                };
                self.arm_put(dst, y)?;
            }
            ("csel", [dst, yes, no, cc]) => {
                let bits = reg(dst)?.1;
                self.arm_put(
                    dst,
                    self.flags
                        .condition(cc)?
                        .ite(&self.arm_operand(yes, bits)?, &self.arm_operand(no, bits)?),
                )?;
            }
            ("csinc", [dst, yes, no, cc]) => {
                let bits = reg(dst)?.1;
                let inc = self.arm_operand(no, bits)?.add(&lit(bits, 1));
                self.arm_put(
                    dst,
                    self.flags
                        .condition(cc)?
                        .ite(&self.arm_operand(yes, bits)?, &inc),
                )?;
            }
            ("rev", [dst, src]) => self.arm_put(dst, self.arm_read(src)?.swap_bytes())?,
            ("cneg", [dst, src, cc]) => {
                let x = self.arm_read(src)?;
                self.arm_put(dst, self.flags.condition(cc)?.ite(&x.neg(), &x))?;
            }
            ("cinc", [dst, src, cc]) => {
                let x = self.arm_read(src)?;
                self.arm_put(dst, x.add(&self.flags.condition(cc)?.zext(x.bits())))?;
            }
            ("cset", [dst, cc]) => {
                self.arm_put(dst, self.flags.condition(cc)?.zext(reg(dst)?.1))?
            }
            ("ldrb" | "strb" | "ldp" | "stp" | "ldr" | "str", _) => {
                return self.arm_memory(ctx, op, &args);
            }
            _ => return Err(format!("unsupported {i:?}")),
        }
        Ok(Flow::Continue)
    }
}
