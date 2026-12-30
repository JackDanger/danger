//! Strict integer operations propagate poison per lane. A select inspects its
//! condition and only the chosen value. Division by zero and signed division
//! overflow are immediate UB even if the result would be discarded.

use super::*;

#[derive(Debug, Clone)]
pub(super) struct Lane {
    pub x: Bv,
    pub ok: Bv,
}
impl Lane {
    pub fn new(x: Bv) -> Self {
        Self {
            x,
            ok: Bv::bool(true),
        }
    }
}

#[derive(Debug, Clone)]
pub(super) enum Val {
    Int(Vec<Lane>),
    Ptr(Pointer),
    Overflow(Lane, Lane),
    Void,
}
impl Val {
    pub fn ty(&self) -> Ty {
        match self {
            Self::Int(xs) => Ty::Int(xs[0].x.bits(), xs.len()),
            Self::Overflow(x, _) => Ty::Overflow(x.x.bits()),
            Self::Ptr(_) => Ty::Ptr,
            Self::Void => Ty::Void,
        }
    }
    pub fn scalar(x: Bv) -> Self {
        Self::Int(vec![Lane::new(x)])
    }
    pub fn lanes(self) -> Result<Vec<Lane>> {
        if let Self::Int(xs) = self {
            Ok(xs)
        } else {
            Err("expected LLVM integer".into())
        }
    }
    pub fn lane(&self) -> Result<&Lane> {
        if let Self::Int(xs) = self
            && xs.len() == 1
        {
            return Ok(&xs[0]);
        }
        Err("expected scalar LLVM integer".into())
    }
    pub fn ptr(&self) -> Result<&Pointer> {
        if let Self::Ptr(p) = self {
            Ok(p)
        } else {
            Err("expected LLVM pointer".into())
        }
    }
    pub fn demand(&self, s: &mut State) {
        match self {
            Self::Int(xs) => {
                for x in xs {
                    s.require(&x.ok)
                }
            }
            Self::Ptr(p) => s.require(&p.ok),
            Self::Overflow(a, b) => s.require(&a.ok.and(&b.ok)),
            Self::Void => {}
        }
    }
}

#[derive(Default)]
struct Flags {
    nuw: bool,
    nsw: bool,
    exact: bool,
    disjoint: bool,
    samesign: bool,
}

impl Flags {
    fn read(op: &str, c: &mut Cur) -> Result<Self> {
        let mut f = Self::default();
        loop {
            if c.eat("nuw") {
                f.nuw = true
            } else if c.eat("nsw") {
                f.nsw = true
            } else if c.eat("exact") {
                f.exact = true
            } else if c.eat("disjoint") {
                f.disjoint = true
            } else if c.eat("samesign") {
                f.samesign = true
            } else {
                break;
            }
        }
        ensure(
            !(f.nuw || f.nsw) || matches!(op, "add" | "sub" | "mul" | "shl" | "trunc"),
            "invalid LLVM nowrap",
        )?;
        ensure(
            !f.exact || matches!(op, "udiv" | "sdiv" | "ashr" | "lshr"),
            "invalid LLVM exact",
        )?;
        ensure(!f.disjoint || op == "or", "invalid LLVM disjoint")?;
        ensure(!f.samesign || op == "icmp", "invalid LLVM samesign")?;
        Ok(f)
    }

    fn binary(&self, s: &mut State, op: &str, a: &Lane, b: &Lane) -> Result<Lane> {
        let x = &a.x;
        let y = &b.x;
        let w = x.bits();
        let zero = Bv::lit(w, 0);
        let mut ok = a.ok.and(&b.ok);
        let r = match op {
            "add" => x.add(y),
            "sub" => x.sub(y),
            "mul" => x.mul(y),
            "and" => x.and(y),
            "or" => x.or(y),
            "xor" => x.xor(y),
            "lshr" => x.lshr(y),
            "ashr" => x.ashr(y),
            "shl" => x.shl(y),
            "udiv" => x.udiv(y),
            "sdiv" => x.sdiv(y),
            "urem" => x.urem(y),
            "srem" => x.srem(y),
            "eq" => x.eqv(y),
            "ne" => x.ne(y),
            "slt" => x.slt(y),
            "sle" => x.sle(y),
            "sgt" => x.sgt(y),
            "sge" => x.sge(y),
            "ult" => x.ult(y),
            "ule" => x.ule(y),
            "ugt" => x.ugt(y),
            "uge" => x.uge(y),
            _ => return Err(format!("unsupported LLVM operation {op}")),
        };
        if matches!(op, "sdiv" | "srem" | "udiv" | "urem") {
            s.require(&ok);
            s.require(&y.ne(&zero));
            if op.starts_with('s') {
                let min = Bv::lit(w, 1 << (w - 1));
                s.require(&x.ne(&min).or(&y.ne(&zero.not())));
            }
        }
        if matches!(op, "shl" | "lshr" | "ashr") {
            ok = ok.and(&y.ult(&Bv::lit(w, w as u128)));
        }
        if self.exact {
            let exact = match op {
                "sdiv" => x.srem(y).eqv(&zero),
                "udiv" => x.urem(y).eqv(&zero),
                _ => r.shl(y).eqv(x),
            };
            ok = ok.and(&exact)
        }
        if self.disjoint {
            ok = ok.and(&x.and(y).eqv(&zero))
        }
        if self.samesign {
            ok = ok.and(&x.slt(&zero).eqv(&y.slt(&zero)))
        }
        for (enabled, signed) in [(self.nuw, false), (self.nsw, true)] {
            if enabled {
                ok = ok.and(&fits(op, x, y, &r, signed)?)
            }
        }
        Ok(Lane { x: r, ok })
    }
}

fn fits(op: &str, x: &Bv, y: &Bv, r: &Bv, signed: bool) -> Result<Bv> {
    let wide = if op == "mul" {
        x.bits() * 2
    } else {
        x.bits() + 1
    };
    let extend = |v: &Bv| if signed { v.sext(wide) } else { v.zext(wide) };
    Ok(match op {
        "add" if !signed => r.uge(x),
        "sub" if !signed => x.uge(y),
        "add" => extend(x).add(&extend(y)).eqv(&extend(r)),
        "sub" => extend(x).sub(&extend(y)).eqv(&extend(r)),
        "mul" => extend(x).mul(&extend(y)).eqv(&extend(r)),
        "shl" if signed => r.ashr(y).eqv(x),
        "shl" => r.lshr(y).eqv(x),
        _ => return Err("invalid LLVM nowrap operation".into()),
    })
}

/// LLVM returns the low word and a separate overflow bit. Both fields
/// are defined even when the corresponding nsw/nuw operation would poison.
pub(super) fn overflow_intrinsic(name: &str) -> Option<(&str, bool, u32)> {
    let (kind, suffix) = name
        .strip_prefix("@llvm.")?
        .split_once(".with.overflow.i")?;
    let bits = match suffix {
        "8" => 8,
        "16" => 16,
        "32" => 32,
        "64" => 64,
        _ => return None,
    };
    let (signed, op) = if let Some(op) = kind.strip_prefix('s') {
        (true, op)
    } else {
        (false, kind.strip_prefix('u')?)
    };
    matches!(op, "add" | "sub" | "mul").then_some((op, signed, bits))
}

/// Scalar overloads with the same return and first operand type. Do not
/// accept a suggestive prefix or a differently mangled width.
pub(super) fn scalar_intrinsic(name: &str) -> Option<(&str, u32)> {
    let (op, suffix) = name.strip_prefix("@llvm.")?.rsplit_once(".i")?;
    let w = match suffix {
        "1" if matches!(op, "smin" | "smax" | "umin" | "umax") => 1,
        "8" if op != "bswap" => 8,
        "16" => 16,
        "32" => 32,
        "64" => 64,
        _ => return None,
    };
    match op {
        "ctpop" | "bswap" | "abs" | "smin" | "smax" | "umin" | "umax" | "usub.sat" | "uadd.sat"
        | "fshl" | "fshr" => Some((op, w)),
        _ => None,
    }
}

fn scalar_call(op: &str, w: u32, args: &[Val], ty: Ty) -> Result<Val> {
    ensure(
        ty == Ty::Int(w, 1),
        "mismatched LLVM intrinsic result width",
    )?;
    let lane = |i: usize| -> Result<&Lane> {
        let arg = args.get(i).ok_or("missing LLVM intrinsic argument")?;
        let width = if op == "abs" && i == 1 { 1 } else { w };
        ensure(
            arg.ty() == Ty::Int(width, 1),
            "invalid LLVM intrinsic operand",
        )?;
        arg.lane()
    };
    let a = &lane(0)?.x;
    let mut ok = lane(0)?.ok.clone();
    for i in 1..args.len() {
        ok = ok.and(&lane(i)?.ok);
    }
    let zero = Bv::lit(w, 0);
    let x = match (op, args.len()) {
        ("ctpop", 1) => a.population(),
        ("bswap", 1) => a.swap_bytes(),
        ("abs", 2) => {
            // The second operand is an immarg. With false, the minimum
            // signed value wraps to itself. With true it poisons the result.
            if lane(1)?.x.constant().ok_or("nonconstant LLVM abs flag")? == 1 {
                ok = ok.and(&a.ne(&Bv::lit(w, 1 << (w - 1))));
            }
            a.slt(&zero).ite(&a.neg(), a)
        }
        ("fshl" | "fshr", 3) => {
            // a:b, shifted modulo the width of one word. Unlike LLVM
            // shl/lshr, an SMT shift by exactly w gives zero. This also
            // handles a count of zero with distinct operands.
            let b = &lane(1)?.x;
            let count = &lane(2)?.x;
            let width = Bv::lit(w, w.into());
            let k = count.and(&Bv::lit(w, (w - 1).into()));
            let rest = width.sub(&k);
            let (left, right) = if op == "fshl" { (k, rest) } else { (rest, k) };
            a.shl(&left).or(&b.lshr(&right))
        }
        (_, 2) => {
            let b = &lane(1)?.x;
            match op {
                "umin" => a.ult(b).ite(a, b),
                "umax" => a.ugt(b).ite(a, b),
                "smin" => a.slt(b).ite(a, b),
                "smax" => a.sgt(b).ite(a, b),
                "usub.sat" => a.ult(b).ite(&zero, &a.sub(b)),
                "uadd.sat" => {
                    let sum = a.add(b);
                    sum.ult(a).ite(&zero.not(), &sum)
                }
                _ => return Err("invalid binary LLVM intrinsic".into()),
            }
        }
        _ => return Err("invalid LLVM intrinsic arity".into()),
    };
    Ok(Val::Int(vec![Lane { x, ok }]))
}

pub(super) fn intrinsic(name: &str, args: &[Val], ty: Ty) -> Result<Val> {
    if let Some((op, w)) = scalar_intrinsic(name) {
        return scalar_call(op, w, args, ty);
    }
    if name == "@llvm.vector.reduce.add.v4i32" {
        let [v] = args else {
            return Err("invalid LLVM reduction arity".into());
        };
        ensure(
            v.ty() == Ty::Int(32, 4) && ty == Ty::Int(32, 1),
            "bad LLVM reduction type",
        )?;
        let sum = v
            .clone()
            .lanes()?
            .into_iter()
            .reduce(|a, b| Lane {
                x: a.x.add(&b.x),
                ok: a.ok.and(&b.ok),
            })
            .ok_or("empty LLVM reduction")?;
        return Ok(Val::Int(vec![sum]));
    }
    let (op, signed, w) =
        overflow_intrinsic(name).ok_or_else(|| format!("unsupported LLVM call {name}"))?;
    let [x, y] = args else {
        return Err("invalid overflow intrinsic arity".into());
    };
    ensure(
        ty == Ty::Overflow(w) && x.ty() == Ty::Int(w, 1) && y.ty() == x.ty(),
        "mismatched LLVM overflow tuple or operands",
    )?;
    let a = x.lane()?;
    let b = y.lane()?;
    let ok = a.ok.and(&b.ok);
    let low = match op {
        "add" => a.x.add(&b.x),
        "sub" => a.x.sub(&b.x),
        "mul" => a.x.mul(&b.x),
        _ => return Err("unexpected LLVM overflow operation".into()),
    };
    // A signed product fits iff its upper bits replicate the sign bit
    // of the truncated product. Keep that comparison explicit in both
    // the bitvector and AnTT obligations.
    let overflow = if op == "mul" && signed {
        // An i8 product also fits exactly in a 32-bit temporary.
        let wide = (w * 2).max(32);
        let full = a.x.sext(wide).mul(&b.x.sext(wide));
        if w == 64 {
            // At doubleword width, test the upper word against bit 63
            // replicated through every bit. The low word is x*y mod 2^64.
            full.extract(127, 64).ne(&low.ashr(&Bv::lit(64, 63)))
        } else {
            full.ne(&full.trunc(w).sext(wide))
        }
    } else {
        fits(op, &a.x, &b.x, &low, signed)?.not()
    };
    Ok(Val::Overflow(
        Lane {
            x: low,
            ok: ok.clone(),
        },
        Lane { x: overflow, ok },
    ))
}

impl Frame {
    pub fn arith(&mut self, m: &Module, op: &str, c: &mut Cur) -> Result<Val> {
        match op {
            "insertelement" => {
                let mut vec = self.typed(m, c)?.lanes()?;
                c.take(",")?;
                let value = self.typed(m, c)?;
                let lane = value.lane()?;
                ensure(
                    vec.len() > 1 && lane.x.bits() == vec[0].x.bits(),
                    "wrong LLVM vector lane type",
                )?;
                c.take(",")?;
                let width = c.width()?;
                ensure(
                    matches!(width, 32 | 64),
                    "unsupported LLVM insertion index width",
                )?;
                let i = c.num()? as usize;
                // An out-of-range insertion poisons the entire vector.
                if let Some(slot) = vec.get_mut(i) {
                    *slot = lane.clone();
                } else {
                    for lane in &mut vec {
                        lane.ok = Bv::bool(false);
                    }
                }
                Ok(Val::Int(vec))
            }
            "extractvalue" => {
                let Val::Overflow(n, b) = self.typed(m, c)? else {
                    return Err("expected overflow tuple".into());
                };
                c.take(",")?;
                Ok(Val::Int(vec![match c.next()? {
                    "0" => n,
                    "1" => b,
                    _ => return Err("invalid LLVM field".into()),
                }]))
            }
            "select" => {
                let cond = self.typed(m, c)?;
                c.take(",")?;
                let yes = self.typed(m, c)?;
                c.take(",")?;
                let no = self.typed(m, c)?;
                ensure(yes.ty() == no.ty(), "mismatched LLVM select")?;
                let mask = cond.lanes()?;
                let yes = yes.lanes()?;
                ensure(
                    (mask.len() == 1 || mask.len() == yes.len()) && mask[0].x.bits() == 1,
                    "invalid LLVM mask",
                )?;
                Ok(Val::Int(
                    yes.iter()
                        .zip(no.lanes()?)
                        .enumerate()
                        .map(|(i, (a, b))| {
                            let sel = &mask[i % mask.len()];
                            Lane {
                                x: sel.x.ite(&a.x, &b.x),
                                ok: sel.ok.and(&sel.x.ite(&a.ok, &b.ok)),
                            }
                        })
                        .collect(),
                ))
            }
            "trunc" | "sext" | "zext" => {
                let f = Flags::read(op, c)?;
                let nneg = op == "zext" && c.eat("nneg");
                let inputs = self.typed(m, c)?.lanes()?;
                c.take("to")?;
                let Ty::Int(width, count) = c.ty()? else {
                    return Err("invalid LLVM cast".into());
                };
                let old = inputs[0].x.bits();
                ensure(
                    count == inputs.len()
                        && if op == "trunc" {
                            old > width
                        } else {
                            old < width
                        },
                    "invalid LLVM cast width",
                )?;
                Ok(Val::Int(
                    inputs
                        .into_iter()
                        .map(|Lane { x, mut ok }| {
                            if nneg {
                                ok = ok.and(&x.sge(&Bv::lit(old, 0)))
                            }
                            let result = match op {
                                "trunc" => x.trunc(width),
                                "sext" => x.sext(width),
                                _ => x.zext(width),
                            };
                            if f.nuw {
                                ok = ok.and(&x.eqv(&result.zext(old)))
                            }
                            if f.nsw {
                                ok = ok.and(&x.eqv(&result.sext(old)))
                            }
                            Lane { x: result, ok }
                        })
                        .collect(),
                ))
            }
            "add" | "sub" | "mul" | "or" | "and" | "xor" | "shl" | "lshr" | "ashr" | "sdiv"
            | "udiv" | "urem" | "srem" | "icmp" => {
                let flags = Flags::read(op, c)?;
                let op = if op == "icmp" {
                    let pred = c.next()?;
                    ensure(
                        matches!(
                            pred,
                            "eq" | "ne"
                                | "sgt"
                                | "sge"
                                | "slt"
                                | "sle"
                                | "ugt"
                                | "uge"
                                | "ult"
                                | "ule"
                        ),
                        "invalid LLVM comparison",
                    )?;
                    pred
                } else {
                    op
                };
                let ty = c.ty()?;
                let a = self.value(m, ty, c)?.lanes()?;
                c.take(",")?;
                let b = self.value(m, ty, c)?.lanes()?;
                Ok(Val::Int(
                    a.iter()
                        .zip(&b)
                        .map(|(a, b)| flags.binary(&mut self.state, op, a, b))
                        .collect::<Result<_>>()?,
                ))
            }
            _ => Err(format!("unsupported LLVM instruction {op}")),
        }
    }
}
