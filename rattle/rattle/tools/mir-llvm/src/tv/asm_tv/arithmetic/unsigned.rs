//! LLVM uses a widened product by a reciprocal for unsigned division.
//! Recognize the exact data flow only. Recovering a plausible divisor
//! merely proposes a rewrite. Z3 and AnTT must check its full-word
//! identity, including the optional correction, before it can be used.
use super::{Bv, Rc, Rewrite, Term, constant, lit, low64, native, pair};

fn shift(v: &Bv) -> Option<(&Bv, u32)> {
    let (x, n) = pair(v, "bvlshr")?;
    let k = u32::try_from(constant(n)?).ok()?;
    (k < v.bits()).then_some((x, k))
}

fn factors(product: &Bv) -> Option<(&Bv, u64)> {
    let (a, b) = pair(product, "bvmul")?;
    for (x, k) in [(a, b), (b, a)] {
        if let Term::Extend(false, y) = &x.0.term
            && product.bits() == 2 * y.bits()
            && let Some(m) = constant(k)
            && m != 0
            && u128::from(m) < 1u128 << y.bits()
        {
            return Some((y, m));
        }
    }
    None
}

// In the add form the multiplier has one more bit. LLVM restores that
// bit with h + ((y - h) >> 1). An x86 LEA starts its sum at literal zero.
fn corrected(v: &Bv) -> Option<(&Bv, &Bv)> {
    fn unbase(v: &Bv) -> &Bv {
        if let Some((zero, x)) = pair(v, "bvadd")
            && zero.constant() == Some(0)
        {
            return x;
        }
        v
    }
    let (a, b) = pair(v, "bvadd")?;
    let (a, b) = (unbase(a), unbase(b));
    for (high, half) in [(a, b), (b, a)] {
        if let Some((diff, 1)) = shift(half)
            && let Some((y, same)) = pair(diff, "bvsub")
            && Rc::ptr_eq(&same.0, &high.0)
        {
            return Some((high, y));
        }
    }
    None
}

pub(super) fn quotient(v: &Bv) -> Option<Rewrite> {
    let w = v.bits();
    let (product, post, correction) = match w {
        // UMULL or two-operand IMUL on zero-extended values, followed
        // by one shift and a read of the low 32 bits of the result.
        32 => {
            let (p, n) = shift(low64(v)?)?;
            (p, n.checked_sub(32)?, None)
        }
        // UMULH or the high half in RDX, with an optional final shift.
        64 => {
            let (sum, n) = shift(v).unwrap_or((v, 0));
            let (h, correction) = match corrected(sum) {
                Some((h, y)) => (h, Some(y)),
                None => (sum, None),
            };
            let Term::Extract(127, 64, p) = &h.0.term else {
                return None;
            };
            if p.bits() != 128 {
                return None;
            }
            (p, n, correction)
        }
        _ => return None,
    };
    let (y, m) = factors(product)?;
    if correction.is_some_and(|other| !Rc::ptr_eq(&other.0, &y.0)) {
        return None;
    }
    let (x, pre) = shift(y).unwrap_or((y, 0));
    let full = 1u128 << w;
    let add = correction.is_some();
    let scale = 1u128.checked_shl(w + post + u32::from(add))?;
    let multiplier = u128::from(m) + if add { full } else { 0 };
    let reduced = scale.div_ceil(multiplier);
    let before = 1u64 << pre;
    let after = 1u64 << post;
    let divisor = reduced.checked_mul(before.into())?;
    if !(2..full).contains(&divisor) || scale.div_ceil(reduced) != multiplier {
        return None;
    }
    let d = u64::try_from(divisor).ok()?;
    let sum = if add {
        format!("(mod (+ h (div (mod (- y h) {full}) 2)) {full})")
    } else {
        "h".to_string()
    };
    // Model *each* shift and wrap. In the 32-bit form, shifting by
    // 32+n is taking the high half then shifting it by n. The result
    // therefore already fits 32 bits.
    let wide = super::super::super::native_cert::pow2(2 * w);
    let smt = format!(
        "(set-logic QF_LIA)
(declare-const x Int)
(assert (and (<= 0 x) (< x {full})))
(define-fun y () Int (div x {before}))
(define-fun h () Int (div (mod (* y {m}) {wide}) {full}))
(assert (distinct (div {sum} {after}) (div x {d})))
(check-sat)
"
    );
    Some(Rewrite {
        replacement: x.udiv(&lit(w, d)),
        proofs: vec![(
            "unsigned-quotient",
            smt,
            native::unsigned_quotient(w, before, m, add, after, d),
        )],
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::tv::smt::Checker;
    use std::collections::BTreeSet;

    fn high(y: &Bv, multiplier: u64) -> Bv {
        y.zext(128).mul(&lit(128, multiplier)).extract(127, 64)
    }

    #[test]
    fn reciprocal_has_to_agree_for_every_input() {
        let x = Bv::var(64, "x");
        let two = lit(64, 2);
        let input = x.lshr(&two);
        let m = 2_951_479_051_793_528_259;
        let quotient_for = |mult| quotient(&high(&input, mult).lshr(&two));
        assert!(quotient_for(m - 1).is_none());
        assert!(quotient_for(m + 1).is_none());
        assert!(quotient_for(0).is_none());
        let negative = input.sext(128).mul(&lit(128, m)).extract(127, 64);
        assert!(quotient(&negative.lshr(&two)).is_none());
        let mut checker = Checker::default();
        let mut seen = BTreeSet::new();
        let rule = quotient_for(m).unwrap();
        assert_eq!(
            rule.apply(&mut checker, &mut seen).unwrap(),
            x.udiv(&lit(64, 100))
        );
        assert_eq!(seen.len(), 1);
        // This is exactly ceil(2^70/100), so even the reciprocal check
        // succeeds. Rounding twice this way gives an incorrect quotient
        // on large inputs. The solver is required to reject the rewrite.
        let rounded = (1u128 << 70).div_ceil(100) as u64;
        let false_rule = quotient(&high(&x, rounded).lshr(&lit(64, 6))).unwrap();
        let err = false_rule.apply(&mut checker, &mut seen).unwrap_err();
        assert!(err.contains("counterexample"), "{err}");
    }

    #[test]
    fn correction_reads_the_same_dividend_and_high_product() {
        let x = Bv::var(64, "x");
        let z = Bv::var(64, "z");
        let m = 5_165_088_340_638_674_453;
        let h = high(&x, m);
        let result = |a: &Bv, b: &Bv, k| h.add(&a.sub(b).lshr(&lit(64, k))).lshr(&lit(64, 4));
        for wrong in [
            result(&z, &h, 1),
            result(&x, &high(&z, m), 1),
            result(&x, &h, 2),
            result(&h, &x, 1),
        ] {
            assert!(quotient(&wrong).is_none());
        }
        let actual = quotient(&result(&x, &h, 1)).unwrap();
        assert_eq!(
            actual
                .apply(&mut Checker::default(), &mut BTreeSet::new())
                .unwrap(),
            x.udiv(&lit(64, 25))
        );
    }
}
