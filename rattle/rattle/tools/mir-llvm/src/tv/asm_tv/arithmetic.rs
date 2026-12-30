//! Prove division and remainder lowerings before using them to simplify
//! machine guards and results. No kernel names, argument positions or guessed
//! predicates enter the proof. If the DAG is not the exact machine idiom,
//! leave it alone. If any arithmetic obligation fails, stop validation.
mod unsigned;
use super::super::native_cert::arithmetic as native;
use super::super::{smt::Checker, sym::Term};
use super::{Bv, Exit, Result, lit};
use std::collections::BTreeSet;
use std::rc::Rc;

fn pair<'a>(v: &'a Bv, op: &str) -> Option<(&'a Bv, &'a Bv)> {
    if let Term::Op(kind, xs) = &v.0.term
        && *kind == op
        && let [a, b] = xs.as_slice()
    {
        Some((a, b))
    } else {
        None
    }
}

// W-register writes on ARM and E-register writes on x86 clear bits 63:32.
// Reading the low word of such a register recovers the value written.
fn word(v: &Bv) -> Option<&Bv> {
    if v.bits() != 32 {
        return None;
    }
    if let Term::Extract(31, 0, x) = &v.0.term
        && let Term::Extend(_, w) = &x.0.term
        && w.bits() == 32
    {
        return Some(w);
    }
    Some(v)
}

fn low64(v: &Bv) -> Option<&Bv> {
    if let Term::Extract(31, 0, x) = &v.0.term
        && x.bits() == 64
    {
        Some(x)
    } else {
        None
    }
}

fn constant(v: &Bv) -> Option<u64> {
    u64::try_from(v.constant()?).ok()
}

fn signed_word(v: &Bv) -> Option<&Bv> {
    if let Term::Extend(true, x) = &v.0.term
        && v.bits() == 64
        && x.bits() == 32
    {
        Some(x)
    } else {
        None
    }
}

const HALF: u64 = 1 << 31;
const FULL: u64 = 1 << 32;

struct Rewrite {
    replacement: Bv,
    proofs: Vec<(&'static str, String, String)>,
}

impl Rewrite {
    fn apply(self, checker: &mut Checker, seen: &mut BTreeSet<String>) -> Result<Bv> {
        for (label, smt, native) in self.proofs {
            if seen.insert(smt.clone()) {
                checker.exclude_smt(&format!("asm-{label}-{}", seen.len()), smt, native)?;
            }
        }
        Ok(self.replacement)
    }
}

// AArch64 SMULL/ASR/ADD/MSUB and x86 MOVSXD/IMUL/SAR/SHR/ADD/IMUL/SUB.
// Machine computes y - d * ((y*m >> k) + ((y*m) >>> 63)) modulo 2^32.
// Prove the full quotient equals trunc(y/d). Truncating either addend
// before the add is equivalent to truncating their sum, modulo 2^32.
fn remainder(guard: &Bv) -> Option<Rewrite> {
    let (r, z) = pair(guard, "=")?;
    if constant(z)? != 0 {
        return None;
    }
    let (x, product) = pair(word(r)?, "bvsub")?;
    let (q, d) = pair(word(product)?, "bvmul")?;
    let d = constant(d)?;
    if !(2..HALF).contains(&d) {
        return None;
    }
    let q = word(q)?;
    let (floor, sign) = if let Some(sum) = low64(q) {
        pair(sum, "bvadd")?
    } else {
        let (a, b) = pair(q, "bvadd")?;
        (low64(a)?, low64(b)?)
    };
    let (p, k) = pair(floor, "bvashr")?;
    let (same, s) = pair(sign, "bvlshr")?;
    if constant(s)? != 63 || same != p {
        return None;
    }
    let (wide, m) = pair(p, "bvmul")?;
    if signed_word(wide)? != x {
        return None;
    }
    let m = constant(m).or_else(|| constant(signed_word(m)?))?;
    let k = constant(k)?;
    // The signed product always fits an i64. Filter changed constants before
    // proposing an expensive proof; passing the filter alone is insufficient.
    if !(1..HALF).contains(&m) || !(32..63).contains(&k) {
        return None;
    }
    let scale = 1u64 << k;
    if m != scale.div_ceil(d) {
        return None;
    }
    let proof = format!(
        "(set-logic QF_LIA)
(declare-const y Int)
(assert (and (<= (- {HALF}) y) (< y {HALF})))
(define-fun q () Int (ite (< y 0) (- (div (- y) {d})) (div y {d})))
(define-fun prod () Int (* y {m}))
(define-fun magic () Int (+ (div prod {scale}) (ite (< prod 0) 1 0)))
(assert (distinct q magic))
(check-sat)
"
    );
    Some(Rewrite {
        replacement: x.srem(&lit(32, d)).eqv(z),
        proofs: vec![("signed-quotient", proof, native::quotient(d, m, scale))],
    })
}

// Recognize only the actual unsigned CMP flags. The ARM branch is HI,
// the x86 branch is A. Neither individual carry nor zero suffices.
fn above(guard: &Bv) -> Option<(&Bv, &Bv)> {
    if let Some((carry, _)) = pair(guard, "bvand") {
        let (a, b) = pair(carry, "bvuge")?;
        let zero = a.sub(b).eqv(&lit(a.bits(), 0));
        if &carry.and(&zero.not()) == guard {
            return Some((a, b));
        }
    }
    if let Term::Op("bvnot", xs) = &guard.0.term
        && let [be] = xs.as_slice()
    {
        let (carry, _) = pair(be, "bvor")?;
        let (a, b) = pair(carry, "bvult")?;
        let zero = a.sub(b).eqv(&lit(a.bits(), 0));
        if carry.or(&zero) == *be {
            return Some((a, b));
        }
    }
    None
}

// ror32(y*multiplier + bias, shift) <= limit tests divisibility by
// d = odd * 2^shift. Split the proof at the intermediate low word to
// avoid asking the solver to bit-blast a large modular product.
fn divisibility(guard: &Bv) -> Option<Rewrite> {
    let (rotated, bound) = above(guard)?;
    let limit = constant(bound)?;
    let (right, left) = pair(word(rotated)?, "bvor")?;
    let (low, s) = pair(right, "bvlshr")?;
    let (same, t) = pair(left, "bvshl")?;
    let shift = constant(s)?;
    if !(1..32).contains(&shift) || same != low || constant(t)? != 32 - shift {
        return None;
    }
    let (a, b) = pair(word(low)?, "bvadd")?;
    let (prod, bias) = if let Some(offset) = constant(a) {
        (b, offset)
    } else {
        (a, constant(b)?)
    };
    let (y, m) = pair(word(prod)?, "bvmul")?;
    let m = constant(m)?;
    let scale = 1u64 << shift;
    let high = FULL / scale;
    // Infer a candidate small odd factor from the bias, then check every
    // immediate. Even if the inference is wrong the lemmas must still hold.
    let odd = HALF.checked_div(bias)?;
    let d = odd.checked_mul(scale)?;
    if !(2..HALF).contains(&d)
        || (odd * m) % FULL != 1
        || bias != (HALF / d) * scale
        || limit != HALF / d + (HALF - 1) / d
    {
        return None;
    }
    let offset = HALF / d;
    let inverse = format!(
        "(set-logic QF_LIA)
(declare-const y Int)
(assert (and (<= (- {HALF}) y) (< y {HALF})))
(define-fun low () Int (mod (+ (* y {m}) {bias}) {FULL}))
(define-fun z () Int (- (mod (+ {HALF} (* (- low {bias}) {odd})) {FULL}) {HALF}))
(assert (distinct y z))
(check-sat)
"
    );
    let domain = format!(
        "(set-logic QF_LIA)
(declare-const low Int)
(assert (and (<= 0 low) (< low {FULL})))
(define-fun y () Int (- (mod (+ {HALF} (* (- low {bias}) {odd})) {FULL}) {HALF}))
(define-fun magic () Bool (<= (+ (div low {scale}) (* (mod low {scale}) {high})) {limit}))
"
    );
    let complete = format!("{domain}(assert (and (= (mod y {d}) 0) (not magic)))\n(check-sat)\n");
    // The quotient witness here is integral even when y is negative.
    let sound = format!(
        "{domain}(assert (and (distinct y (* {d} (- (div low {scale}) {offset}))) magic))\n(check-sat)\n"
    );
    let [inverse_proof, complete_proof, sound_proof] = native::rotate(m, bias, odd, scale, limit);
    Some(Rewrite {
        replacement: y.srem(&lit(32, d)).ne(&lit(32, 0)),
        proofs: vec![
            ("multiply-inverse", inverse, inverse_proof),
            ("rotate-complete", complete, complete_proof),
            ("rotate-sound", sound, sound_proof),
        ],
    })
}

// Match just a quotient and a multiply-subtract of the exact same
// dividend and divisor. The zero result of DIV for divisor zero must be
// explicit. The independently checked lemma covers both signs and the
// modular wrap of MIN / -1. No division range is assumed here.
fn variable_remainder(value: &Bv) -> Option<Rewrite> {
    let width = value.bits();
    let written = |v: &Bv| match width {
        32 => word(v).cloned(),
        64 => Some(v.clone()),
        _ => None,
    };
    let result = written(value)?;
    let (x, product) = pair(&result, "bvsub")?;
    let (a, b) = pair(product, "bvmul")?;
    let zero = lit(width, 0);
    for (q, d) in [(a, b), (b, a)] {
        let quotient = written(q)?;
        let arm_div = |v: Bv| d.eqv(&zero).ite(&zero, &v);
        let rem = if quotient == arm_div(x.sdiv(d)) {
            x.srem(d)
        } else if quotient == arm_div(x.udiv(d)) {
            x.urem(d)
        } else {
            continue;
        };
        let modulus = 1u128 << width;
        let smt = format!(
            "(set-logic QF_NIA)
(declare-const a Int)
(declare-const d Int)
(assert (>= a 0))
(assert (>= d 0))
(define-fun p () Int (ite (= d 0) 0 (* d (div a d))))
(define-fun r () Int (ite (= d 0) a (mod a d)))
(define-fun pos ((x Int)) Int (mod x {modulus}))
(define-fun neg ((x Int)) Int (pos (- (pos x))))
(define-fun sub ((x Int) (y Int)) Int (pos (- x y)))
(assert (or (distinct (sub (pos a) (pos p)) (pos r))
            (distinct (sub (neg a) (neg p)) (neg r))))
(check-sat)
"
        );
        return Some(Rewrite {
            replacement: rem,
            proofs: vec![("div-mod", smt, native::variable_remainder(modulus))],
        });
    }
    None
}

fn visit(v: &Bv, checker: &mut Checker, seen: &mut BTreeSet<String>, depth: usize) -> Result<Bv> {
    if depth >= 256 {
        return Ok(v.clone());
    }
    if let Some(step) = remainder(v).or_else(|| divisibility(v)) {
        return step.apply(checker, seen);
    }
    if let Term::Op(kind, xs) = &v.0.term
        && v.bits() == 1
    {
        match (*kind, xs.as_slice()) {
            // Maintain shared decision prefixes across exits. A rewritten
            // descendant needs a new parent, but copying an unchanged node
            // would prevent fold_paths from recognizing the same branch.
            ("bvnot", [x]) => {
                let inner = visit(x, checker, seen, depth + 1)?;
                if !Rc::ptr_eq(&x.0, &inner.0) {
                    return Ok(inner.not());
                }
            }
            ("bvand", [x, y]) => {
                let left = visit(x, checker, seen, depth + 1)?;
                let right = visit(y, checker, seen, depth + 1)?;
                if !Rc::ptr_eq(&x.0, &left.0) || !Rc::ptr_eq(&y.0, &right.0) {
                    return Ok(left.and(&right));
                }
            }
            _ => (),
        }
    }
    Ok(v.clone())
}

pub(in super::super) fn normalize(exits: &mut [Exit], checker: &mut Checker) -> Result<()> {
    let mut seen = BTreeSet::new();
    for exit in exits {
        exit.state.path = visit(&exit.state.path, checker, &mut seen, 0)?;
        if let Some(step) =
            variable_remainder(&exit.value).or_else(|| unsigned::quotient(&exit.value))
        {
            exit.value = step.apply(checker, &mut seen)?;
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::super::{Flags, Target, rotate_right};
    use super::*;

    #[test]
    fn div_mod_needs_exact_register_flow_and_a_checked_lemma() {
        for bits in [32, 64] {
            let x = Bv::var(bits, "arg0");
            let y = Bv::var(bits, "arg1");
            let z = Bv::var(bits, "arg2");
            let zero = lit(bits, 0);
            let one = lit(bits, 1);
            for (q, rem) in [(x.udiv(&y), x.urem(&y)), (x.sdiv(&y), x.srem(&y))] {
                let arm = y.eqv(&zero).ite(&zero, &q);
                let msub = |a: &Bv, b: &Bv, c: &Bv| c.sub(&a.zext(64).trunc(bits).mul(b));
                for changed in [
                    msub(&arm, &z, &x),
                    msub(&arm, &y, &z),
                    msub(&q, &y, &x),
                    msub(&y.eqv(&zero).ite(&one, &q), &y, &x),
                    x.add(&arm.mul(&y)),
                ] {
                    assert!(variable_remainder(&changed).is_none());
                }
                let rule = variable_remainder(&msub(&arm, &y, &x)).unwrap();
                let mut seen = BTreeSet::new();
                let mut checker = Checker::default();
                assert_eq!(rule.apply(&mut checker, &mut seen).unwrap(), rem);
                assert_eq!(seen.len(), 1);
            }
        }
    }

    #[test]
    fn unchanged_branches_keep_identity_and_rewrites_keep_obligations() {
        let flag = Bv::var(1, "flag");
        let unchanged = flag.and(&flag.not()).not();
        let mut checker = Checker::pending();
        let mut seen = BTreeSet::new();
        let kept = visit(&unchanged, &mut checker, &mut seen, 0).unwrap();
        assert!(Rc::ptr_eq(&unchanged.0, &kept.0));
        assert!(seen.is_empty());

        let y = Bv::var(32, "y");
        let prod = y.sext(64).mul(&lit(64, 1374389535));
        let q = prod.ashr(&lit(64, 39)).add(&prod.lshr(&lit(64, 63)));
        let check = y.sub(&q.trunc(32).mul(&lit(32, 400))).eqv(&lit(32, 0));
        let normalized = remainder(&check).unwrap().replacement;
        for (left, right, desired) in [
            (&unchanged, &check, unchanged.and(&normalized)),
            (&check, &unchanged, normalized.and(&unchanged)),
        ] {
            let original = left.and(right).not();
            let rewritten = visit(&original, &mut checker, &mut seen, 0).unwrap();
            assert!(!Rc::ptr_eq(&original.0, &rewritten.0));
            assert_eq!(rewritten, desired.not());
            assert_eq!(seen.len(), 1);
            assert_eq!(checker.obligations().len(), 1);
        }
    }

    #[test]
    fn changed_multiplier_shift_or_bound_is_not_normalized() {
        let y = Bv::var(32, "y");
        let test = |m, k, limit| {
            let r = rotate_right(&y.mul(&lit(32, m)).add(&lit(32, 85899344)), k);
            let b = lit(32, limit);
            let flags = Flags::arith(&r, &b, &r.sub(&b), true, Target::Aarch64);
            divisibility(&flags.condition("hi").unwrap())
        };
        assert!(test(3264175145, 2, 42949672).is_some());
        assert!(test(3264175144, 2, 42949672).is_none());
        assert!(test(3264175145, 3, 42949672).is_none());
        assert!(test(3264175145, 2, 42949673).is_none());

        let quotient = |m, k| {
            let prod = y.sext(64).mul(&lit(64, m));
            let q = prod.ashr(&lit(64, k)).add(&prod.lshr(&lit(64, 63)));
            remainder(&y.sub(&q.trunc(32).mul(&lit(32, 400))).eqv(&lit(32, 0)))
        };
        assert!(quotient(1374389535, 39).is_some());
        assert!(quotient(1374389534, 39).is_none());
        assert!(quotient(1374389535, 40).is_none());
    }
}
