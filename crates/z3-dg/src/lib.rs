//! Pure-Danger (`.dg`) Z3 SMT solver implementation. Its files are in
//! `dangerc/src/formal/control/solver/z3_dg`, and `build.rs` compiles them. It is a crate of its own so that an
//! edit of the prover does not build it again, and so that it is fast in every profile.
//! 100% of the solver, theories, optimizer, and CLI REPL are written in pure Danger (`.dg`) with
//! embedded formal `spec`/`invariant`/`expect` models verified by `danger test`.

// `Term::not` makes a term, as `Term::and` does.
#![allow(clippy::should_implement_trait)]

pub mod big {
    include!(concat!(env!("OUT_DIR"), "/big.rs"));
}

pub mod sat {
    include!(concat!(env!("OUT_DIR"), "/sat.rs"));
}

pub mod smt2 {
    include!(concat!(env!("OUT_DIR"), "/smt2.rs"));
}

pub mod euf {
    include!(concat!(env!("OUT_DIR"), "/euf.rs"));
}

pub mod lia {
    include!(concat!(env!("OUT_DIR"), "/lia.rs"));
}

pub mod bv {
    include!(concat!(env!("OUT_DIR"), "/bv.rs"));
}

pub mod fp {
    include!(concat!(env!("OUT_DIR"), "/fp.rs"));
}

pub mod nia {
    include!(concat!(env!("OUT_DIR"), "/nia.rs"));
}

pub mod adt_str {
    include!(concat!(env!("OUT_DIR"), "/adt_str.rs"));
}

pub mod quant {
    include!(concat!(env!("OUT_DIR"), "/quant.rs"));
}

pub mod tactics {
    include!(concat!(env!("OUT_DIR"), "/tactics.rs"));
}

pub mod solver {
    include!(concat!(env!("OUT_DIR"), "/solver.rs"));
}

pub mod cli {
    include!(concat!(env!("OUT_DIR"), "/cli.rs"));
}

pub use cli::cli_main;

#[cfg(test)]
mod big_tests {
    use super::big::{BigInt, BigRat};

    fn int(s: &str) -> BigInt {
        BigInt::parse_decimal(s).expect("a decimal")
    }

    /// Numbers of one to twelve limbs, of both signs, with runs of zero and all-one limbs.
    fn numbers() -> Vec<BigInt> {
        let mut state = 0x9e37_79b9_7f4a_7c15u64;
        let mut next = move || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state
        };
        let mut out = Vec::new();
        for n in 0..400 {
            let limbs = 1 + n % 12;
            let mut v = BigInt::zero();
            let base = BigInt::from_u128(1 << 64);
            for _ in 0..limbs {
                let limb = match next() % 4 {
                    0 => u64::MAX,
                    1 => 0,
                    _ => next(),
                };
                v = &(&v * &base) + &BigInt::from_u64(limb);
            }
            out.push(if next() % 2 == 0 { -v } else { v });
        }
        out.extend(["1", "-1", "2", "170141183460469231731687303715884105727", "-170141183460469231731687303715884105728",
            "340282366920938463463374607431768211456", "18446744073709551616"].map(int));
        out
    }

    #[test]
    fn division_gcd_and_rationals_agree_with_their_definitions() {
        let all = numbers();
        for (i, a) in all.iter().enumerate() {
            for b in all.iter().skip(i % 7).step_by(7) {
                if b.is_zero() {
                    continue;
                }
                let (q, r) = a.div_rem(b);
                assert_eq!(&(&q * b) + &r, *a, "{a} = q * {b} + r");
                assert!(r.abs() < b.abs() && (r.is_zero() || r.is_neg() == a.is_neg()), "{a} rem {b} = {r}");
                let g = BigInt::gcd(a, b);
                assert!(g.is_pos() && a.div_rem(&g).1.is_zero() && b.div_rem(&g).1.is_zero(), "gcd({a}, {b}) = {g}");
                assert!(BigInt::gcd(&a.div_rem(&g).0, &b.div_rem(&g).0).is_one(), "gcd({a}, {b}) = {g} is not the greatest");
                let (x, y) = (BigRat::new(a.clone(), b.clone()), BigRat::new(b.clone(), a.clone().max(BigInt::one())));
                for (op, got, want) in [
                    ("+", &x + &y, BigRat::new(&(&x.num * &y.den) + &(&y.num * &x.den), &x.den * &y.den)),
                    ("-", &x - &y, BigRat::new(&(&x.num * &y.den) - &(&y.num * &x.den), &x.den * &y.den)),
                    ("*", &x * &y, BigRat::new(&x.num * &y.num, &x.den * &y.den)),
                    ("/", &x / &y, BigRat::new(&x.num * &y.den, &x.den * &y.num)),
                ] {
                    assert!(got == want && got.den.is_pos() && BigInt::gcd(&got.num, &got.den).is_one(), "{x} {op} {y} = {got}, not {want}");
                }
                assert_eq!(x.cmp(&y), (&x.num * &y.den).cmp(&(&y.num * &x.den)), "{x} against {y}");
            }
        }
    }

    #[test]
    fn small_values_divide_as_the_machine_does() {
        for a in [-1_000_000_007i128, -65_536, -9, -1, 0, 1, 7, 4_294_967_296, i128::from(i64::MAX), i128::MAX, i128::MIN + 1] {
            for b in [-3i128, -1, 1, 2, 9, 1 << 40, i128::MAX] {
                let (q, r) = BigInt::from_i128(a).div_rem(&BigInt::from_i128(b));
                assert_eq!((q.to_i128(), r.to_i128()), (Some(a / b), Some(a % b)), "{a} / {b}");
            }
        }
    }

    #[test]
    fn smt_core_minimize_drops_redundant_named_assertions() {
        use super::solver::Session;
        // Redundant chain + direct contradiction: with `:smt.core.minimize true`,
        // only a minimal unsatisfiable subset is returned for both LIA and BV.
        let lia_script = r#"
(set-option :produce-unsat-cores true)
(set-option :smt.core.minimize true)
(declare-const x Int)
(declare-const y Int)
(assert (! (> x 10) :named a_hi))
(assert (! (< x 5) :named a_lo))
(assert (! (= y (+ x 1)) :named a_extra1))
(assert (! (> y 0) :named a_extra2))
(assert (! (< (+ x y) 100) :named a_extra3))
(check-sat)
(get-unsat-core)
"#;
        let mut s = Session::new();
        let out = s.eval_script(lia_script).unwrap();
        assert_eq!(out[0], "unsat");
        assert_eq!(out[1], "(a_hi a_lo)", "expected minimal LIA core, got {}", out[1]);

        let bv_script = r#"
(set-option :produce-unsat-cores true)
(set-option :smt.core.minimize true)
(declare-const a (_ BitVec 8))
(declare-const b (_ BitVec 8))
(assert (! (= a #x01) :named b_one))
(assert (! (= a #x02) :named b_two))
(assert (! (= b (bvadd a #x03)) :named b_noise1))
(assert (! (bvugt b #x00) :named b_noise2))
(check-sat)
(get-unsat-core)
"#;
        let mut s2 = Session::new();
        let out2 = s2.eval_script(bv_script).unwrap();
        assert_eq!(out2[0], "unsat");
        assert_eq!(out2[1], "(b_one b_two)", "expected minimal BV core, got {}", out2[1]);
    }

    #[test]
    fn online_lia_respects_zero_remaining_rlimit() {
        use super::solver::Session;
        let script = r#"
(set-option :rlimit 5)
(declare-const x Int)
(declare-const y Int)
(declare-const b Bool)
(assert (or b (> (+ x y) 10)))
(assert (or (not b) (< (+ x (* 2 y)) 3)))
(assert (= (- x y) 4))
(assert (>= x 0))
(assert (>= y 0))
(check-sat)
"#;
        let mut s = Session::new();
        let out = s.eval_script(script).unwrap();
        assert_eq!(out[0], "unknown", "expected unknown under tiny rlimit, got {:?}", out);
    }

    #[test]
    fn lia_rebuild_from_orig_preserves_bloated_when_empty() {
        let mut lia = super::lia::LiaSolver::new();
        lia.bloated = true;
        lia.reset_bounds();
        assert!(lia.bloated, "reset_bounds must not clear bloated when orig_rows is empty");
    }

    #[test]
    fn array_extensionality_and_is_int_are_sound_in_every_polarity() {
        use super::solver::Session;
        let arr_unsat = r#"
(declare-const a (Array Int Int))
(declare-const b (Array Int Int))
(declare-const x Int)
(assert (= (select a 0) 1))
(assert (= (select b 0) 2))
(assert (=> (not (= a b)) (= x 1)))
(assert (= x 0))
(check-sat)
"#;
        let mut s = Session::new();
        assert_eq!(s.eval_script(arr_unsat).unwrap()[0], "unsat");

        let arr_eq_false_unsat = r#"
(declare-const a (Array Int Int))
(declare-const b (Array Int Int))
(assert (= a ((as const (Array Int Int)) 0)))
(assert (= b ((as const (Array Int Int)) 0)))
(assert (= (= a b) false))
(check-sat)
"#;
        let mut s2 = Session::new();
        assert_eq!(s2.eval_script(arr_eq_false_unsat).unwrap()[0], "unsat");

        let arr_sat = r#"
(declare-const a (Array Int Int))
(declare-const b (Array Int Int))
(declare-const x Int)
(assert (= (select a 0) 1))
(assert (= (select b 0) 1))
(assert (=> (not (= a b)) (= x 1)))
(assert (= x 0))
(check-sat)
"#;
        let mut s3 = Session::new();
        assert_eq!(s3.eval_script(arr_sat).unwrap()[0], "sat");

        let is_int_unsat = r#"
(declare-const x Real)
(assert (= x 1.0))
(assert (not (is_int x)))
(check-sat)
"#;
        let mut s4 = Session::new();
        assert_eq!(s4.eval_script(is_int_unsat).unwrap()[0], "unsat");

        let is_int_sat = r#"
(declare-const x Real)
(assert (= x 1.5))
(assert (not (is_int x)))
(check-sat)
"#;
        let mut s5 = Session::new();
        assert_eq!(s5.eval_script(is_int_sat).unwrap()[0], "sat");
    }

    #[test]
    fn named_array_def_stays_in_unsat_core() {
        use super::solver::Session;
        let script = r#"
(set-option :produce-unsat-cores true)
(declare-const a (Array Int Int))
(declare-const b (Array Int Int))
(assert (! (= a (store b 0 42)) :named def_a))
(assert (! (= (select a 0) 99) :named read_a))
(check-sat)
(get-unsat-core)
"#;
        let mut s = Session::new();
        let out = s.eval_script(script).unwrap();
        assert_eq!(out[0], "unsat");
        assert!(out[1].contains("def_a") && out[1].contains("read_a"), "core missing def_a or read_a: {}", out[1]);

        let cond_script = r#"
(declare-const a (Array Int Int))
(declare-const b (Array Int Int))
(assert (or (= a (store b 0 42)) (= a (store b 0 7))))
(assert (not (= (select a 0) 42)))
(assert (not (= (select a 0) 7)))
(check-sat)
"#;
        let mut s2 = Session::new();
        assert_eq!(s2.eval_script(cond_script).unwrap()[0], "unsat");
    }

    #[test]
    fn nelson_oppen_shares_real_constants_in_uflra() {
        use super::solver::Session;
        let script = r#"
(declare-fun f (Real) Int)
(declare-const x Real)
(assert (<= x 1.0))
(assert (>= x 1.0))
(assert (= (f 1.0) 10))
(assert (= (f x) 20))
(check-sat)
"#;
        let mut s = Session::new();
        assert_eq!(s.eval_script(script).unwrap()[0], "unsat");
    }

    #[test]
    fn cdcl_cache_reuses_base_without_leaking_delta_parted_axioms() {
        use super::solver::Session;
        let script = r#"
(declare-fun f (Int) Int)
(declare-const x Int)
(assert (>= (ite (> x 0) x 1) 1))
(push 1)
(assert (= (f x) 10))
(assert (= (+ (f x) 1) 11))
(check-sat)
(pop 1)
(push 1)
(assert (= (f x) 10))
(assert (= (+ (f x) 1) 5))
(check-sat)
(pop 1)
"#;
        let mut s = Session::new();
        let out = s.eval_script(script).unwrap();
        assert_eq!(out, vec!["sat", "unsat"], "{out:?}");
    }

    #[test]
    fn bv_cegar_respects_tight_rlimit() {
        use super::solver::Session;
        let script = r#"
(set-option :rlimit 20)
(declare-const a (Array (_ BitVec 32) (_ BitVec 32)))
(declare-const i (_ BitVec 32))
(declare-const j (_ BitVec 32))
(declare-const x (_ BitVec 32))
(declare-const y (_ BitVec 32))
(assert (= i j))
(assert (not (= (select a i) (select a j))))
(assert (= (bvudiv x y) #x00000003))
(assert (bvugt y #x00000001))
(check-sat)
"#;
        let mut s = Session::new();
        let out = s.eval_script(script).unwrap();
        assert_eq!(out[0], "unknown", "expected unknown under tight BV rlimit, got {out:?}");
    }

    #[test]
    fn round4_cdcl_cache_parted_sort_and_cross_frame_array_row() {
        use super::solver::Session;
        let sort_script = r#"
(declare-fun f (Int) Int)
(declare-fun g (Int) Real)
(declare-const x Int)
(assert (>= x 0))
(push 1)
(assert (= (f x) 1))
(check-sat)
(pop 1)
(push 1)
(assert (= (g x) 1.5))
(check-sat)
(pop 1)
"#;
        let mut s = Session::new();
        assert_eq!(s.eval_script(sort_script).unwrap(), vec!["sat", "sat"]);

        let row_script1 = r#"
(declare-const a (Array Int Int))
(declare-const b (Array Int Int))
(assert (= (select a 0) 1))
(push 1)
(assert (= a (store b 0 2)))
(check-sat)
(pop 1)
"#;
        let mut s = Session::new();
        assert_eq!(s.eval_script(row_script1).unwrap(), vec!["unsat"]);

        let row_script2 = r#"
(declare-const p Bool)
(declare-const a (Array Int Int))
(declare-const b (Array Int Int))
(assert (or p (= a (store b 0 2))))
(push 1)
(assert (not p))
(assert (= (select a 0) 1))
(check-sat)
(pop 1)
"#;
        let mut s = Session::new();
        assert_eq!(s.eval_script(row_script2).unwrap(), vec!["unsat"]);
    }

    #[test]
    fn round4_array_conflicts_aliasing_const_distinct_and_nary_eq() {
        use super::solver::Session;
        let cases = [
            r#"(declare-const a (Array Int Int)) (declare-const b (Array Int Int)) (assert (= a (store b 0 1))) (assert (= a (store b 0 2))) (assert (= (select a 0) 2)) (check-sat)"#,
            r#"(declare-const a (Array Int Int)) (assert (= (store a 0 1) (store a 0 2))) (check-sat)"#,
            r#"(assert (= ((as const (Array Int Int)) 0) ((as const (Array Int Int)) 1))) (check-sat)"#,
            r#"(declare-const a (Array Int Int)) (declare-const b (Array Int Int)) (assert (= a (store b 0 1))) (assert (= a b)) (assert (= (select b 0) 2)) (check-sat)"#,
            r#"(declare-const a (Array Int Int)) (declare-const b (Array Int Int)) (assert (= a (store ((as const (Array Int Int)) 0) 0 0))) (assert (= b ((as const (Array Int Int)) 0))) (assert (distinct a b)) (check-sat)"#,
            r#"(declare-const a (Array Int Int)) (declare-const b (Array Int Int)) (declare-const c (Array Int Int)) (assert (= a b c)) (assert (= (select a 0) 1)) (assert (= (select c 0) 2)) (check-sat)"#,
        ];
        for (i, script) in cases.iter().enumerate() {
            let mut s = Session::new();
            let out = s.eval_script(script).unwrap();
            assert_eq!(out, vec!["unsat"], "case {i} failed: {out:?}");
        }
    }

    #[test]
    fn round4_nelson_oppen_int_real_to_real_sharing() {
        use super::solver::Session;
        let s1 = r#"
(declare-fun f (Real) Int)
(declare-const x Int)
(assert (= x 1))
(assert (= (f (to_real x)) 10))
(assert (= (f 1.0) 20))
(check-sat)
"#;
        let mut s = Session::new();
        assert_eq!(s.eval_script(s1).unwrap(), vec!["unsat"]);

        let s2 = r#"
(declare-fun f (Real) Int)
(assert (= (f (to_real 1)) 10))
(assert (= (f 1.0) 20))
(check-sat)
"#;
        let mut s = Session::new();
        assert_eq!(s.eval_script(s2).unwrap(), vec!["unsat"]);
    }

    #[test]
    fn round4_bv_nary_array_eq_distinct_and_incremental_def_div() {
        use super::solver::Session;
        let eq3 = r#"
(declare-const a (Array (_ BitVec 8) (_ BitVec 8)))
(declare-const b (Array (_ BitVec 8) (_ BitVec 8)))
(declare-const c (Array (_ BitVec 8) (_ BitVec 8)))
(assert (= a b c))
(assert (= (select a #x00) #x01))
(assert (= (select c #x00) #x02))
(check-sat)
"#;
        let mut s = Session::new();
        assert_eq!(s.eval_script(eq3).unwrap(), vec!["unsat"]);

        let dist3 = r#"
(declare-const a (Array (_ BitVec 8) (_ BitVec 8)))
(declare-const b (Array (_ BitVec 8) (_ BitVec 8)))
(declare-const c (Array (_ BitVec 8) (_ BitVec 8)))
(assert (distinct a b c))
(assert (= a c))
(check-sat)
"#;
        let mut s = Session::new();
        assert_eq!(s.eval_script(dist3).unwrap(), vec!["unsat"]);

        let div_inc = r#"
(declare-const x (_ BitVec 16))
(declare-const y (_ BitVec 16))
(define-fun d () (_ BitVec 16) (bvudiv x y))
(assert (bvugt y #x0000))
(push 1)
(assert (= x #x000a))
(assert (= y #x0002))
(assert (= d #x0005))
(check-sat)
(pop 1)
(push 1)
(assert (= x #x000c))
(assert (= y #x0003))
(assert (= d #x0005))
(check-sat)
(pop 1)
"#;
        let mut s = Session::new();
        assert_eq!(s.eval_script(div_inc).unwrap(), vec!["sat", "unsat"]);
    }
}
