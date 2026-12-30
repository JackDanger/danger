//! Fold literal operations and normalize packed lanes *before*
//! translating into Nat. No assumptions from control flow or Z3 are used.
use super::*;
fn node(bits: u32, term: Term) -> Bv {
    Bv(Rc::new(Expr { bits, term }))
}
fn same(a: &Bv, b: &Bv) -> bool {
    Rc::ptr_eq(&a.0, &b.0)
        || (a.bits() == b.bits()
            && match (&a.0.term, &b.0.term) {
                (Term::Var(x), Term::Var(y)) => x == y,
                (Term::Lit(x), Term::Lit(y)) => x == y,
                _ => false,
            })
}
fn extract(hi: u32, lo: u32, x: &Bv) -> Bv {
    match &x.0.term {
        Term::Extend(_, inner) if hi < inner.bits() => extract(hi, lo, inner),
        Term::Extract(_, offset, inner) => extract(hi + offset, lo + offset, inner),
        Term::Op("concat", pair) if pair.len() == 2 => {
            let n = pair[1].bits();
            if hi < n {
                extract(hi, lo, &pair[1])
            } else if lo >= n {
                extract(hi - n, lo - n, &pair[0])
            } else {
                x.extract(hi, lo)
            }
        }
        _ => x.extract(hi, lo),
    }
}
fn offset(a: &Bv, by: u128) -> Bv {
    let n = Bv::lit(a.bits(), by);
    if n.constant() == Some(0) {
        return a.clone();
    }
    if let Term::Op("bvadd", ys) = &a.0.term {
        if let Some(k) = ys[1].constant() {
            return offset(&ys[0], k.wrapping_add(by));
        }
        return ys[0].add(&offset(&ys[1], by));
    }
    a.add(&n)
}
// Conservative set of bit positions that can be one. This works solely
// from operand widths, literals and the operations below. It never trusts
// LLVM's disjoint flag or a precondition. Bound recursion on shared DAGs.
pub(super) fn possible_ones(x: &Bv, fuel: u8) -> u128 {
    let full = u128::MAX >> (128 - x.bits());
    if fuel == 0 {
        return full;
    }
    let mask = |a: &Bv| possible_ones(a, fuel - 1);
    match &x.0.term {
        Term::Lit(n) => *n,
        Term::Extract(_, lo, y) => (mask(y) >> lo) & full,
        Term::Extend(false, y) => mask(y),
        Term::Op(op, xs) => match (*op, xs.as_slice()) {
            ("bvand", [a, b]) => mask(a) & mask(b),
            ("bvor", [a, b]) => mask(a) | mask(b),
            ("bvshl" | "bvlshr", [a, b]) if let Some(k) = b.constant() => {
                if k >= u128::from(x.bits()) {
                    0
                } else if *op == "bvshl" {
                    (mask(a) << k) & full
                } else {
                    mask(a) >> k
                }
            }
            _ => full,
        },
        _ => full,
    }
}

fn simple(op: &'static str, w: u32, xs: &[Bv]) -> Option<Bv> {
    let lit = |v| Bv::lit(w, v);
    let mask = u128::MAX.checked_shr(128 - w).unwrap_or(0);
    if let [a] = xs {
        if op == "bvnot" {
            if let Term::Op("bvnot", ys) = &a.0.term {
                return Some(ys[0].clone());
            }
            return a.constant().map(|n| lit(!n));
        }
        if op == "bvneg" {
            return a.constant().map(|n| lit(n.wrapping_neg()));
        }
    }
    if let [c, y, n] = xs
        && op == "ite"
    {
        return Some(if same(y, n) { y.clone() } else { c.ite(y, n) });
    }
    let [a, b] = xs else { return None };
    if same(a, b) {
        match op {
            "=" | "bvule" | "bvuge" => return Some(Bv::bool(true)),
            "distinct" | "bvult" | "bvugt" => return Some(Bv::bool(false)),
            "bvsub" | "bvxor" => return Some(lit(0)),
            "bvand" | "bvor" => return Some(a.clone()),
            _ => (),
        }
    }
    if let (Some(x), Some(y)) = (a.constant(), b.constant()) {
        return Some(match op {
            "bvadd" => lit(x.wrapping_add(y)),
            "bvsub" => lit(x.wrapping_sub(y)),
            "bvand" => lit(x & y),
            "bvor" => lit(x | y),
            "bvxor" => lit(x ^ y),
            "=" => Bv::bool(x == y),
            "distinct" => Bv::bool(x != y),
            "bvult" => Bv::bool(x < y),
            "bvule" => Bv::bool(x <= y),
            "bvugt" => Bv::bool(x > y),
            "bvuge" => Bv::bool(x >= y),
            _ => return None,
        });
    }
    if op == "bvsub" {
        if b.constant() == Some(0) {
            return Some(a.clone());
        }
        if let Term::Op("bvadd", ys) = &a.0.term
            && same(&ys[0], b)
        {
            return Some(ys[1].clone());
        }
    }
    if op == "bvadd"
        && let Some(by) = b.constant()
    {
        return Some(offset(a, by));
    }
    for (x, y) in [(a, b), (b, a)] {
        if let Some(k) = y.constant() {
            match op {
                "bvadd" | "bvor" | "bvxor" if k == 0 => return Some(x.clone()),
                "bvand" if k == 0 => return Some(lit(0)),
                "bvand" if k == mask => return Some(x.clone()),
                "bvor" if k == mask => return Some(lit(mask)),
                _ => (),
            }
        }
    }
    None
}
// Small scalar goals are already cheap. Keep the original spelling of
// these, and of any goal that would collapse to a bare truth value.
pub(super) fn prepare(x: &Bv) -> Result<Bv> {
    const SMALL_SCALAR: usize = 128;
    let mut seen = std::collections::HashSet::new();
    let mut stack = vec![x];
    let mut simplify = false;
    while let Some(v) = stack.pop() {
        if !seen.insert(Rc::as_ptr(&v.0)) {
            continue;
        }
        if seen.len() > 20_000 || v.bits() > 128 {
            return Err("native source budget".into());
        }
        simplify |= v.bits() == 0;
        match &v.0.term {
            Term::Var(_) | Term::Lit(_) => (),
            Term::Extract(_, _, a) | Term::Extend(_, a) => stack.push(a),
            Term::Op(op, xs) => {
                simplify |= *op == "bvor" && v.bits() > 1;
                simplify |= *op == "bvashr" && xs.last().is_some_and(|x| x.constant().is_none());
                stack.extend(xs);
            }
        }
    }
    if !simplify && seen.len() < SMALL_SCALAR {
        return Ok(x.clone());
    }
    fn visit(x: &Bv, seen: &mut HashMap<*const Expr, Bv>, depth: usize) -> Result<Bv> {
        if depth > MAX_DEPTH {
            return Err("native simplification limit".into());
        }
        let ptr = Rc::as_ptr(&x.0);
        if let Some(v) = seen.get(&ptr) {
            return Ok(v.clone());
        }
        let w = x.bits();
        let v = match &x.0.term {
            Term::Var(_) | Term::Lit(_) => x.clone(),
            Term::Extract(hi, lo, a) => extract(*hi, *lo, &visit(a, seen, depth + 1)?),
            Term::Extend(signed, a) => {
                let y = visit(a, seen, depth + 1)?;
                if *signed { y.sext(w) } else { y.zext(w) }
            }
            Term::Op(op, xs) => {
                let ys = xs
                    .iter()
                    .map(|z| visit(z, seen, depth + 1))
                    .collect::<Result<Vec<_>>>()?;
                simple(op, w, &ys).unwrap_or_else(|| node(w, Term::Op(op, ys)))
            }
        };
        seen.insert(ptr, v.clone());
        Ok(v)
    }
    let reduced = visit(x, &mut HashMap::new(), 0)?;
    if reduced.constant().is_some() {
        return Ok(x.clone());
    }
    Ok(reduced)
}

// LLVM may unroll "or disjoint" pointers base+(cursor|k) and check each
// for non-null, alongside each disjointness precondition cursor&k==0.
// Recognize *all* pairs k=1..mask, never an incomplete or mixed run. For
// mask=2^n-1 the disjointness conditions are exactly cursor%2^n=0.
// Under them cursor|k is cursor+k, and a modular address wraps to
// zero at one of those offsets iff its start is greater than MAX-mask.
pub(super) fn pointer_run(v: &Bv) -> Option<(&Bv, &Bv, &Bv, u64)> {
    fn pair<'a>(x: &'a Bv, kind: &str) -> Option<(&'a Bv, &'a Bv)> {
        if let Term::Op(op, xs) = &x.0.term
            && *op == kind
            && let [a, b] = xs.as_slice()
        {
            Some((a, b))
        } else {
            None
        }
    }
    fn negated<'a>(x: &'a Bv, kind: &str) -> Option<&'a Bv> {
        if let Term::Op("bvnot", xs) = &x.0.term
            && let [expr] = xs.as_slice()
            && let Some((z, zero)) = pair(expr, kind)
            && zero.constant() == Some(0)
        {
            Some(z)
        } else {
            None
        }
    }
    fn item(x: &Bv) -> Option<(&Bv, &Bv, &Bv, u64)> {
        let (rest, null) = pair(x, "bvor")?;
        let (base, index) = pair(negated(null, "distinct")?, "bvadd")?;
        let (cursor, k) = pair(index, "bvor")?;
        let (prefix, overlap) = pair(rest, "bvor")?;
        let (c, i) = pair(negated(overlap, "=")?, "bvand")?;
        if cursor.bits() != 64 || base.bits() != 64 || !same(cursor, c) || !same(k, i) {
            return None;
        }
        Some((prefix, base, cursor, u64::try_from(k.constant()?).ok()?))
    }
    let (mut rest, base, cursor, mask) = item(v)?;
    if !(3..=63).contains(&mask) || !(mask + 1).is_power_of_two() {
        return None;
    }
    for i in (1..mask).rev() {
        let (prefix, b, c, k) = item(rest)?;
        if !same(base, b) || !same(cursor, c) || i != k {
            return None;
        }
        rest = prefix;
    }
    Some((rest, base, cursor, mask))
}
