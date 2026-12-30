use super::super::sym::Mem;
use super::*;

#[test]
fn quantifies_words_and_never_interpolates_input_syntax() {
    let x = Bv::var(128, "end\naxiom p");
    let proof = render(&x.ne(&x)).unwrap();
    assert!(
        proof
            .contains("(x0 : ℕ) → x0 < 340282366920938463463374607431768211456 → query x0 ≡ false")
    );
    assert!(proof.contains("(not (eqb x0 x0))"));
    assert!(!proof.contains("axiom"));
    assert!(render(&x).is_err());
    assert!(render(&x.zext(129).eqv(&x.zext(129))).is_err());
    assert!(render(&x.udiv(&x).eqv(&x)).is_err());
}

#[test]
fn literal_bit_test_includes_exactly_the_set_offsets() {
    let offset = Bv::var(32, "pos");
    let code = render(&Bv::lit(32, 0x8000_0005).lshr(&offset).extract(0, 0)).unwrap();
    for bit in 0..32 {
        assert_eq!(
            code.contains(&format!("(eqb x0 {bit})")),
            [0, 2, 31].contains(&bit)
        );
    }
}

#[test]
fn right_shift_replicates_the_sign_only_at_word_width_minus_one() {
    let word = Bv::var(32, "word");
    let check = |amount| {
        render(
            &word
                .ashr(&Bv::lit(32, amount))
                .and(&Bv::lit(32, 9))
                .eqv(&Bv::lit(32, 0)),
        )
    };
    assert!(
        check(31)
            .unwrap()
            .contains("(cond (ltb x0 2147483648) 0 9)")
    );
    assert!(check(30).unwrap().contains("4294967296 - 4"));
}

#[test]
fn stores_are_compared_at_the_target_address() {
    let heap = Mem::input();
    let addr = Bv::var(64, "dest");
    let mut changed = heap.clone();
    changed.store(&addr, &Bv::var(8, "value"));
    let code = render(&changed.array.ne(&heap.array)).unwrap();
    assert!(code.contains("(not (preserves_byte x0 x1 x2))"));
    assert!(code.contains("x1 < 18446744073709551616"));
    assert!(code.contains("x2 < 256"));
}

#[test]
fn lane_proofs_share_templates_but_never_conflate_distinct_addresses() {
    let heap = Mem::input();
    let addr = Bv::var(64, "base");
    let packed = heap.load(&addr, 64).zext(128);
    let checks = |delta: u32| {
        (0..8)
            .fold(Bv::bool(true), |acc, i| {
                let byte = heap.load(&addr.add(&Bv::lit(64, u128::from(i + delta))), 8);
                let lane = packed.extract(8 * i + 7, 8 * i);
                acc.and(&byte.eqv(&lane))
            })
            .not()
    };
    assert!(!render(&checks(0)).unwrap().contains("pub valid0"));
    let good = render_proof(&checks(0), true).unwrap();
    assert!(good.main.contains("pub valid0 : (x : ℕ) → lane0 x ≡ true"));
    let control = good.control.as_ref().unwrap();
    assert_eq!(control.matches("(f0 ").count(), 8);
    assert!(control.contains("pub control"));
    assert!(!control.contains("lane0"));
    assert!(!good.main.contains("pub control"));
    let module = Source::control_name(control);
    assert!(
        good.main
            .starts_with(&format!("from tv.{module} use query, control\n"))
    );
    assert!(good.main.contains("λ t. valid0 t i"));
    assert!(good.main.contains("p ∙ control"));
    let wrong = render_proof(&checks(1), true).unwrap();
    assert!(wrong.control.is_none());
    assert!(!wrong.main.contains("pub valid0"));
    assert_eq!(wrong.main.matches("% 256").count(), 9);
}

#[test]
fn pointer_runs_require_every_offset_of_the_same_base() {
    let x = Bv::var(64, "cursor");
    let base = Bv::var(64, "base");
    let previous = Bv::var(1, "previous");
    let add = |rest: &Bv, p: &Bv, k| {
        let value = Bv::lit(64, k);
        let zero = Bv::lit(64, 0);
        rest.or(&x.and(&value).eqv(&zero).not())
            .or(&p.add(&x.or(&value)).ne(&zero).not())
    };
    let first = add(&previous, &base, 1);
    let complete = add(&add(&first, &base, 2), &base, 3);
    assert_eq!(
        reduce::pointer_run(&complete),
        Some((&previous, &base, &x, 3))
    );
    assert!(reduce::pointer_run(&add(&first, &base, 3)).is_none());
    assert!(reduce::pointer_run(&add(&add(&first, &x, 2), &base, 3)).is_none());
    assert!(reduce::pointer_run(&add(&complete, &base, 4)).is_none());
    // Exhaustively exercise both sides of the modular interval identity
    // on small words, including address wrap and unaligned cursors.
    for mask in [3_u8, 7, 15, 31, 63] {
        for pos in 0..=u8::MAX {
            for base in 0..=u8::MAX {
                let bad = (1..=mask).any(|i| pos & i != 0 || base.wrapping_add(pos | i) == 0);
                assert_eq!(
                    bad,
                    pos % (mask + 1) != 0 || base.wrapping_add(pos) > u8::MAX - mask
                );
            }
        }
    }
}

#[test]
fn large_scalar_folding_preserves_live_predicates_and_literal_goals() {
    fn guarded(condition: Bv) -> Bv {
        (0..70).fold(condition, |p, _| p.and(&Bv::bool(true)))
    }
    let word = Bv::var(16, "word");
    let comparison = word.ult(&Bv::lit(16, 17));
    let code = render(&guarded(comparison.clone())).unwrap();
    assert!(code.contains("ltb x0 17"));
    assert_eq!(code.matches("let t").count(), 1);
    for bit in [true, false] {
        let original = guarded(Bv::bool(bit));
        let kept = reduce::prepare(&original).unwrap();
        assert!(Rc::ptr_eq(&original.0, &kept.0));
    }
}

use std::{fs, path::PathBuf};
struct Temp(PathBuf);
impl Drop for Temp {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn arena() -> Temp {
    use std::time::{SystemTime, UNIX_EPOCH};
    let stamp = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let dir = std::env::temp_dir().join(format!("danger-tv-{}-{stamp}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    Temp(dir)
}

#[test]
fn a_non_decreasing_backedge_cannot_certify_termination() {
    use super::super::certificate::{THEOREM, run_antt};
    let root = arena();
    let src = root.0.join("src");
    fs::create_dir(&src).unwrap();
    fs::write(src.join("Lib.antt"), "pub mod TranslationValidation\n").unwrap();
    // Relax both the transition and its induction lemma to allow a
    // stuttering step. No decrease in the available fuel is justified.
    let stuttering = THEOREM
        .replace("rank u < rank t", "rank u < suc (rank t)")
        .replace("x < y → y < suc f", "x < suc y → y < suc f");
    assert_ne!(stuttering, THEOREM);
    fs::write(src.join("TranslationValidation.antt"), stuttering).unwrap();
    let rejected = run_antt(&root.0).unwrap_err();
    assert!(
        rejected.contains("less_fuel") && rejected.contains("TacticRefused"),
        "{rejected}"
    );
}

#[test]
fn scalar_certificates_need_both_fault_and_overlap_detection() {
    use super::super::certificate::{THEOREM, run_antt};
    let root = arena();
    let src = root.0.join("src");
    fs::create_dir(&src).unwrap();
    fs::write(src.join("Lib.antt"), "pub mod TranslationValidation\n").unwrap();
    for unchecked in ["p && bad", "p && matched xs"] {
        let weakened = THEOREM.replace("p && (matched xs || bad)", unchecked);
        assert_ne!(weakened, THEOREM);
        fs::write(src.join("TranslationValidation.antt"), weakened).unwrap();
        let rejected = run_antt(&root.0).unwrap_err();
        assert!(
            rejected.contains("unique_exit") && rejected.contains("TypeMismatch"),
            "{rejected}"
        );
    }
}

// Exercise the same AnTT entry point and composition type as real bundles.
// Distinct arities make the two proof types definitionally different.
#[test]
fn paired_refutations_reject_swapped_proofs_and_a_false_query_claim() {
    use super::super::certificate::{THEOREM, run_antt};
    let root = arena();
    let src = root.0.join("src");
    fs::create_dir(&src).unwrap();
    let put = |name: &str, text: &str| fs::write(src.join(format!("{name}.antt")), text).unwrap();
    put(
        "Lib",
        "pub mod TranslationValidation\npub mod Domain\npub mod Left\npub mod Right\npub mod Instances\n",
    );
    put("TranslationValidation", THEOREM);
    put("Domain", &inhabited(&Bv::bool(true), &[]).unwrap());
    let a = Bv::var(8, "a");
    let b = Bv::var(8, "b");
    let left = |n| render(&a.add(&Bv::lit(8, n)).eqv(&a)).unwrap();
    put("Left", &left(1));
    put("Right", &render(&a.eqv(&b).and(&a.ne(&b))).unwrap());
    let instance = |pair: &str| {
        let tags = "(1, 2, 3, 4) (1, 2, 3, 5) (1, 2, 3, 6) (1, 2, 3, 7) (1, 2, 3, 8)";
        put(
            "Instances",
            &format!(
                "from tv.TranslationValidation use Evidence, Failure, discharge, pack, reject_pair
use tv.Domain as D
use tv.Left as L
use tv.Right as R

pub witness : Evidence D.Inhabited L.Refutation L.Violation
    (L.Refutation × R.Refutation) (Failure L.Violation R.Violation)
    R.Refutation R.Violation {tags}
witness = pack D.sat (discharge L.unsat L.refute)
    (discharge ({pair}) (reject_pair L.refute R.refute))
    (discharge R.unsat R.refute) {tags}
"
            ),
        );
    };
    instance("L.unsat, R.unsat");
    run_antt(&root.0).unwrap();
    instance("R.unsat, L.unsat");
    let swapped = run_antt(&root.0).unwrap_err();
    assert!(swapped.contains("Instances.antt"), "{swapped}");
    instance("L.unsat, R.unsat");
    let normal = fs::read_to_string(src.join("Instances.antt")).unwrap();
    put(
        "Instances",
        &normal.replace("L.refute R.refute", "L.refute L.refute"),
    );
    assert!(run_antt(&root.0).unwrap_err().contains("Instances.antt"));
    for change in ["", "(discharge L.unsat L.refute)"] {
        put(
            "Instances",
            &normal.replace("(discharge R.unsat R.refute)", change),
        );
        assert!(run_antt(&root.0).unwrap_err().contains("Instances.antt"));
    }
    put("Instances", &normal);
    put("Left", &left(0));
    let tampered = run_antt(&root.0).unwrap_err();
    assert!(
        tampered.contains("Left.antt") && tampered.contains("NoProofFound"),
        "{tampered}"
    );
}

#[test]
fn check_array_updates_division_signed_shift_and_domain_witness() {
    use super::super::certificate::run_antt;
    let root = arena();
    let src = root.0.join("src");
    fs::create_dir(&src).unwrap();
    let put = |name: &str, text: String| fs::write(src.join(format!("{name}.antt")), text).unwrap();
    put(
        "Lib",
        "pub mod TranslationValidation\npub mod Read\npub mod Division\npub mod Shift\npub mod Domain\n".into(),
    );
    put(
        "TranslationValidation",
        super::super::certificate::THEOREM.into(),
    );
    let a = Bv::var(64, "addr");
    let b = Bv::var(64, "probe");
    let x = Bv::var(8, "x");
    let mut mem = Mem::input();
    let old = mem.load(&b, 8);
    mem.store(&a, &x);
    let expected = a.eqv(&b).ite(&x, &old);
    let read = mem.load(&b, 8);
    put("Read", render(&read.ne(&expected)).unwrap());
    let k = Bv::lit(8, 4);
    let recover = x.udiv(&k).mul(&k).add(&x.urem(&k));
    put("Division", render(&recover.ne(&x)).unwrap());
    let sign = x.ashr(&Bv::lit(8, 1)).extract(7, 7);
    put("Shift", render(&sign.ne(&x.extract(7, 7))).unwrap());
    let flag = Bv::var(1, "arg1");
    assert!(inhabited(&flag, &[0, 2]).is_err());
    let word = Bv::var(16, "arg0").slt(&Bv::lit(16, 0));
    assert!(inhabited(&word, &[65536]).is_err());
    let mixed = word.and(&flag);
    put("Domain", inhabited(&mixed, &[65535, 1]).unwrap());
    run_antt(&root.0).unwrap();
    put("Domain", inhabited(&mixed, &[65535, 0]).unwrap());
    assert!(run_antt(&root.0).unwrap_err().contains("Domain.antt"));
    let domain = word;
    put("Domain", inhabited(&domain, &[65535]).unwrap());
    run_antt(&root.0).unwrap();
    put("Domain", inhabited(&domain, &[1]).unwrap());
    assert!(run_antt(&root.0).unwrap_err().contains("Domain.antt"));
    put("Domain", inhabited(&domain, &[65535]).unwrap());
    put("Read", render(&read.ne(&x)).unwrap());
    assert!(run_antt(&root.0).unwrap_err().contains("Read.antt"));
}

#[test]
fn native_variable_quotients_match_smt_for_both_signs_zero_and_overflow() {
    use super::super::{certificate::run_antt, smt::Checker};
    let root = arena();
    let src = root.0.join("src");
    fs::create_dir(&src).unwrap();
    let x = Bv::var(8, "arg0");
    let y = Bv::var(8, "arg1");
    let byte = |v: u8| Bv::lit(8, u128::from(v));
    let mut lib = String::new();
    let mut checker = Checker::default();
    for (index, (a, b)) in [
        (17u8, 5u8),
        (239, 5),
        (17, 251),
        (239, 251),
        (128, 255),
        (255, 128),
        (0, 0),
        (17, 0),
        (239, 0),
        (128, 0),
    ]
    .into_iter()
    .enumerate()
    {
        let m = a as i8;
        let n = b as i8;
        let (uq, ur, sq, sr) = if n == 0 {
            (255, a, if m < 0 { 1 } else { 255 }, a)
        } else {
            (
                a / b,
                a % b,
                m.wrapping_div(n) as u8,
                m.wrapping_rem(n) as u8,
            )
        };
        let equation = x
            .udiv(&y)
            .eqv(&byte(uq))
            .and(&x.urem(&y).eqv(&byte(ur)))
            .and(&x.sdiv(&y).eqv(&byte(sq)))
            .and(&x.srem(&y).eqv(&byte(sr)));
        let point = x.eqv(&byte(a)).and(&y.eqv(&byte(b)));
        let label = format!("Case{index}");
        checker
            .exclude(&label, &point.and(&equation.not()))
            .unwrap();
        fs::write(
            src.join(format!("{label}.antt")),
            inhabited(&equation, &[a.into(), b.into()]).unwrap(),
        )
        .unwrap();
        lib.push_str(&format!("pub mod {label}\n"));
    }
    fs::write(src.join("Lib.antt"), lib).unwrap();
    run_antt(&root.0).unwrap();
}

#[test]
fn native_population_requires_the_real_power_of_two_domain() {
    use super::super::{
        certificate::{THEOREM, run_antt},
        smt::Checker,
    };
    let root = arena();
    let src = root.0.join("src");
    fs::create_dir(&src).unwrap();
    fs::write(src.join("TranslationValidation.antt"), THEOREM).unwrap();
    let mut lib = String::from("pub mod TranslationValidation\n");
    let mut checker = Checker::default();
    for w in [8, 16, 32, 64] {
        let x = Bv::var(w, "arg0");
        let z = Bv::lit(w, 0);
        let one = Bv::lit(w, 1);
        let masked = x.and(&x.sub(&one)).eqv(&z);
        let domain = x.ne(&z).and(&masked);
        let wrong = domain.and(&x.population().ne(&one));
        let label = format!("Population{w}");
        checker.exclude(&label, &wrong).unwrap();
        let proof = render(&wrong).unwrap();
        assert!(proof.contains(&format!("(population {w} x0)")));
        fs::write(src.join(format!("{label}.antt")), proof).unwrap();
        lib.push_str(&format!("pub mod {label}\n"));
    }
    fs::write(src.join("Lib.antt"), lib).unwrap();
    run_antt(&root.0).unwrap();
    // Zero passes the mask test. Dropping the nonzero premise makes
    // the proposed refutation false for this one concrete input.
    let x = Bv::var(8, "arg0");
    let one = Bv::lit(8, 1);
    let wrong = x
        .and(&x.sub(&one))
        .eqv(&Bv::lit(8, 0))
        .and(&x.population().ne(&one));
    assert!(
        checker
            .exclude("zero", &wrong)
            .unwrap_err()
            .contains("counterexample")
    );
    fs::write(src.join("Population8.antt"), render(&wrong).unwrap()).unwrap();
    assert!(run_antt(&root.0).unwrap_err().contains("Population8.antt"));
}

#[test]
fn both_checkers_prove_a_memmove_snapshot_and_detect_forward_copying() {
    use super::super::{
        certificate::run_antt,
        ir_tv,
        smt::Checker,
        sym::{Param, Sig},
    };
    use crate::target::Target;

    let ir = "declare void @llvm.memmove.p0.p0.i64(ptr, ptr, i64, i1)
    define i32 @f(ptr %a, i64 %n) {
    entry:
    %next = getelementptr inbounds i8, ptr %a, i64 1
    call void @llvm.memmove.p0.p0.i64(ptr %next, ptr %a, i64 2, i1 false)
    ret i32 0
    }";
    let sig = Sig {
        name: "f".into(),
        params: vec![
            Param::Ptr {
                len: 1,
                writable: true,
            },
            Param::Int {
                bits: 64,
                signed: false,
            },
        ],
        ret: 32,
        signed: false,
    };
    let args = [Bv::lit(64, 16), Bv::lit(64, 3)];
    let exit = ir_tv::lift(ir, &sig, &args, Target::Aarch64, true)
        .unwrap()
        .remove(0);
    // Every initial heap is possible. At address 18 we must read the
    // *original* byte at 17 despite the immediately preceding store.
    let read = |m: &Mem, address| m.load(&Bv::lit(64, address), 8);
    let original = Mem::input();
    let observed = read(&exit.state.mem, 18);
    let wrong = |origin| exit.state.bad.or(&observed.ne(&read(&original, origin)));
    let mut checker = Checker::default();
    checker.exclude("memmove snapshot", &wrong(17)).unwrap();
    checker.feasible(&wrong(16)).unwrap();
    let root = arena();
    let src = root.0.join("src");
    fs::create_dir(&src).unwrap();
    fs::write(
        src.join("Lib.antt"),
        "pub mod TranslationValidation\npub mod Snapshot\n",
    )
    .unwrap();
    fs::write(
        src.join("TranslationValidation.antt"),
        super::super::certificate::THEOREM,
    )
    .unwrap();
    let check = |origin| {
        fs::write(src.join("Snapshot.antt"), render(&wrong(origin)).unwrap()).unwrap();
        run_antt(&root.0)
    };
    check(17).unwrap();
    let rejected = check(16).unwrap_err();
    assert!(
        rejected.contains("Snapshot.antt") && rejected.contains("NoProofFound"),
        "{rejected}"
    );
}

#[test]
fn identical_control_does_not_allow_reusing_a_different_lane_proof() {
    use super::super::certificate::run_antt;
    let heap = Mem::input();
    let base = Bv::var(64, "base");
    let make = |addr: &Bv, left, right| {
        let byte = || heap.load(addr, 8);
        let lhs = byte().add(&Bv::lit(8, left));
        let rhs = byte().add(&Bv::lit(8, right));
        render_proof(&lhs.eqv(&rhs).not(), true).unwrap()
    };
    let a = make(&base, 1, 1);
    let b = make(&base, 9, 9);
    let bad = make(&base, 9, 10);
    let shifted = make(&base.add(&Bv::lit(64, 1)), 9, 9);
    let common = a.control.as_deref().unwrap();
    assert_eq!(b.control.as_deref(), Some(common));
    assert_eq!(bad.control.as_deref(), Some(common));
    assert_ne!(shifted.control.as_deref(), Some(common));
    assert_ne!(a.main, b.main);
    assert_ne!(bad.main, b.main);
    let module = Source::control_name(common);
    let root = arena();
    let src = root.0.join("src");
    fs::create_dir(&src).unwrap();
    let put = |name: &str, text: &str| fs::write(src.join(format!("{name}.antt")), text).unwrap();
    put("Lib", &format!("pub mod {module}\npub mod A\npub mod B\n"));
    put(&module, common);
    put("A", &a.main);
    put("B", &b.main);
    run_antt(&root.0).unwrap();
    put("B", &bad.main);
    let rejected = run_antt(&root.0).unwrap_err();
    assert!(
        rejected.contains("B.antt") && rejected.contains("NoProofFound"),
        "{rejected}"
    );
}

#[test]
fn addition_for_packed_fields_requires_a_disjoint_mask_over_all_inputs() {
    let mut c = super::super::smt::Checker::default();
    let a = Bv::var(32, "a");
    let b = Bv::var(32, "b");
    let l = |n| Bv::lit(32, n);
    let high = a.and(&l(255)).shl(&l(24));
    let mid = b.lshr(&l(8)).and(&l(0xff00));
    let low = b.extract(7, 0).zext(32);
    let overlap = b.and(&l(0x1000000));
    for expr in [
        high.clone(),
        mid.clone(),
        low.clone(),
        high.or(&mid).or(&low),
        a.lshr(&l(32)),
        a.shl(&l(128)),
        a.shl(&b),
        a.ashr(&l(16)),
        b.extract(9, 2).sext(32),
    ] {
        for fuel in [0, 1, 8] {
            let mask = l(reduce::possible_ones(&expr, fuel));
            c.exclude("mask covers all ones", &expr.and(&mask).ne(&expr))
                .unwrap();
        }
    }
    let combine = |x: &Bv, y: &Bv| x.or(y).ne(&x.add(y));
    let packed = combine(&high, &mid.or(&low));
    c.exclude("disjoint masks", &packed).unwrap();
    assert!(!render(&packed).unwrap().contains("bit_or"));
    for rhs in [&overlap, &b.shl(&a), &low.or(&overlap)] {
        let shared = combine(&high, rhs);
        c.feasible(&shared).unwrap();
        assert!(render(&shared).unwrap().contains("bit_or"));
    }
}

#[test]
fn kernel_rejects_wrong_reciprocals_even_when_rounded_up() {
    use super::super::certificate::run_antt;
    let root = arena();
    let src = root.0.join("src");
    fs::create_dir(&src).unwrap();
    fs::write(src.join("Lib.antt"), "pub mod Division\n").unwrap();
    let verify = |before, m, add, after, d| {
        fs::write(
            src.join("Division.antt"),
            arithmetic::unsigned_quotient(64, before, m, add, after, d),
        )
        .unwrap();
        run_antt(&root.0)
    };
    verify(4, 2_951_479_051_793_528_259, false, 4, 100).unwrap();
    verify(1, 5_165_088_340_638_674_453, true, 16, 25).unwrap();
    for result in [
        verify(4, 2_951_479_051_793_528_258, false, 4, 100),
        verify(1, 5_165_088_340_638_674_454, true, 16, 25),
        verify(1, (1u128 << 70).div_ceil(100) as u64, false, 64, 100),
    ] {
        let failure = result.unwrap_err();
        assert!(failure.contains("TacticRefused"), "{failure}");
    }
}

#[test]
fn four_path_proofs_must_cover_the_exact_query() {
    use super::super::certificate::run_antt;
    let x = Bv::var(8, "x");
    let y = Bv::var(8, "y");
    let equal = |a: &Bv, n| a.eqv(&Bv::lit(8, n));
    let impossible = |a: &Bv, n| equal(a, n).and(&equal(a, n + 1));
    let first = impossible(&x, 0)
        .or(&impossible(&y, 2))
        .or(&impossible(&x, 4));
    let query = first.or(&impossible(&y, 6));
    let proof = render(&query).unwrap();
    assert_eq!(proof.matches("pub deny").count(), 4);
    assert!(!render(&first).unwrap().contains("pub deny"));
    assert!(
        !render_proof(&query, true)
            .unwrap()
            .main
            .contains("pub deny")
    );

    let root = arena();
    let src = root.0.join("src");
    fs::create_dir(&src).unwrap();
    fs::write(src.join("Lib.antt"), "pub mod Paths\n").unwrap();
    let check = |text: &str| {
        fs::write(src.join("Paths.antt"), text).unwrap();
        run_antt(&root.0)
    };
    check(&proof).unwrap();
    // All arm proofs are valid, but duplicating one to omit the final
    // disjunct cannot have the stated type of the original refutation.
    let stale = proof.replace(" || deny3 ", " || deny2 ");
    assert_ne!(proof, stale);
    let err = check(&stale).unwrap_err();
    assert!(err.contains("BoundaryMismatch"), "{err}");
    // A satisfiable final arm cannot acquire its own local refutation.
    let simple = render(&first.or(&equal(&y, 6))).unwrap();
    assert!(!simple.contains("pub deny"));
    let bad = render(&first.or(&equal(&y, 6).and(&equal(&x, 1)))).unwrap();
    assert_eq!(bad.matches("pub deny").count(), 4);
    let err = check(&bad).unwrap_err();
    assert!(err.contains("NoProofFound"), "{err}");
}

#[test]
fn guarded_paths_must_refute_the_original_memory_query() {
    use super::super::certificate::run_antt;
    let address = Bv::var(64, "address");
    let byte = Mem::input().load(&address, 8);
    let generate = |count, last| {
        let arm = |k| address.eqv(&Bv::lit(64, k)).and(&byte.eqv(&Bv::lit(8, k)));
        let terms = (1..count).fold(arm(last), |x, k| x.or(&arm(k)));
        render(&address.eqv(&Bv::lit(64, 0)).and(&terms)).unwrap()
    };
    let proof = generate(36, 36);
    assert_eq!(proof.matches("pub branchProof").count(), 36);
    assert!(!generate(49, 49).contains("pub joined"));
    let root = arena();
    let src = root.0.join("src");
    fs::create_dir(&src).unwrap();
    fs::write(src.join("Lib.antt"), "pub mod Guarded\n").unwrap();
    let check = |text: &str| {
        fs::write(src.join("Guarded.antt"), text).unwrap();
        run_antt(&root.0)
    };
    check(&proof).unwrap();
    // Drop one disjunct only from the path, leaving every local proof intact.
    let stale = proof.replace(" || p35 i", "");
    assert_ne!(proof, stale);
    let err = check(&stale).unwrap_err();
    assert!(err.contains("BoundaryMismatch"), "{err}");
    // Address zero with a zero byte satisfies the injected disjunct.
    let err = check(&generate(36, 0)).unwrap_err();
    assert!(err.contains("NoProofFound"), "{err}");
}

#[test]
fn checked_vector_address_rule_detects_one_lane_wrapping_to_zero() {
    use super::super::certificate::{THEOREM, run_antt};
    let root = arena();
    let src = root.0.join("src");
    fs::create_dir(&src).unwrap();
    fs::write(
        src.join("Lib.antt"),
        "pub mod TranslationValidation\npub mod Cursor\n",
    )
    .unwrap();
    fs::write(src.join("TranslationValidation.antt"), THEOREM).unwrap();

    // At this base the last lane has address MAX. Moving by a single
    // byte takes it to zero. A separated copy of the alignment test
    // alone would accept the latter.
    let index = Bv::var(64, "cursor");
    let base = Bv::var(64, "start");
    let zero = Bv::lit(64, 0);
    let formula = |start: u64| {
        let domain = index.eqv(&zero).and(&base.eqv(&Bv::lit(64, start.into())));
        let mut fault = base.ne(&zero).not();
        for j in 1..32 {
            let k = Bv::lit(64, j);
            fault = fault
                .or(&index.and(&k).eqv(&zero).not())
                .or(&base.add(&index.or(&k)).ne(&zero).not());
        }
        domain.and(&fault)
    };
    let mut checker = super::super::smt::Checker::default();
    let check = |predicate: &Bv| {
        let body = render_proof(predicate, true).unwrap();
        assert!(body.main.contains(" || cursor_fault "));
        fs::write(src.join("Cursor.antt"), body.main).unwrap();
        run_antt(&root.0)
    };
    let safe = formula(u64::MAX - 31);
    checker.exclude("last address is MAX", &safe).unwrap();
    check(&safe).unwrap();
    let wraps = formula(u64::MAX - 30);
    checker.feasible(&wraps).unwrap();
    let err = check(&wraps).unwrap_err();
    assert!(err.contains("NoProofFound"), "{err}");
}

#[test]
fn wrapping_range_agrees_with_an_independent_word_interval() {
    use super::super::certificate::{THEOREM, run_antt};
    let root = arena();
    let src = root.0.join("src");
    fs::create_dir(&src).unwrap();
    fs::write(src.join("TranslationValidation.antt"), THEOREM).unwrap();
    let mut lib = String::from("pub mod TranslationValidation\n");
    let mut checker = super::super::smt::Checker::default();
    // A wrapping interval contains MAX and zero. The boundary test uses
    // neither branch of the solver's interval formula nor natural numbers.
    for w in [1, 8, 16, 32, 64] {
        let word = Bv::var(w, "x");
        let lit = |n| Bv::lit(w, n);
        let lo = lit(u128::MAX);
        let hi = lit(u128::from(w != 1));
        let expected = if w == 1 {
            word.clone()
        } else {
            word.eqv(&lo).or(&word.eqv(&lit(0)))
        };
        let bad = expected.ne(&word.in_range(&lo, &hi));
        checker.exclude("wrapped interval", &bad).unwrap();
        let proof = render(&bad).unwrap();
        assert!(proof.contains("(in_range "));
        lib.push_str(&format!("pub mod Range{w}\n"));
        fs::write(src.join(format!("Range{w}.antt")), proof).unwrap();
    }
    fs::write(src.join("Lib.antt"), lib).unwrap();
    run_antt(&root.0).unwrap();

    let x = Bv::var(8, "x");
    let incorrect = x
        .eqv(&Bv::lit(8, 1))
        .and(&x.in_range(&Bv::lit(8, 255), &Bv::lit(8, 2)));
    checker.feasible(&incorrect).unwrap();
    fs::write(src.join("Range8.antt"), render(&incorrect).unwrap()).unwrap();
    let err = run_antt(&root.0).unwrap_err();
    assert!(err.contains("NoProofFound"), "{err}");
}

#[test]
fn a_pair_of_byte_stores_may_be_equal_at_different_addresses() {
    use super::super::{
        certificate::{THEOREM, run_antt},
        smt::Checker,
    };
    let heap = Mem::input();
    let a = Bv::var(64, "a");
    let c = Bv::var(64, "c");
    let b = Bv::var(8, "b");
    let d = Bv::var(8, "d");
    let put = |dest: &Bv, data: &Bv| {
        let mut mem = heap.clone();
        mem.store(dest, data);
        mem.array
    };
    let before_a = heap.load(&a, 8);
    let before_c = heap.load(&c, 8);
    let left = put(&a, &b);
    let right = put(&c, &d);
    let untouched = before_a.eqv(&b).and(&before_c.eqv(&d));
    let expected = a.eqv(&c).and(&b.eqv(&d)).or(&untouched);
    let mut checker = Checker::default();
    checker
        .exclude("two writes", &left.eqv(&right).ne(&expected))
        .unwrap();
    checker.feasible(&untouched.and(&a.ne(&c))).unwrap();

    let root = arena();
    let src = root.0.join("src");
    fs::create_dir(&src).unwrap();
    fs::write(
        src.join("Lib.antt"),
        "pub mod TranslationValidation\npub mod Effects\n",
    )
    .unwrap();
    fs::write(src.join("TranslationValidation.antt"), THEOREM).unwrap();
    let check = |formula: &Bv| {
        let proof = render(formula).unwrap();
        assert!(proof.contains("(same_updates "));
        fs::write(src.join("Effects.antt"), proof).unwrap();
        run_antt(&root.0)
    };
    let same = put(&a, &before_a)
        .ne(&put(&c, &before_c))
        .or(&heap.array.ne(&put(&a, &before_a)));
    checker.exclude("unchanged bytes", &same).unwrap();
    check(&same).unwrap();
    check(&left.eqv(&right).ne(&expected)).unwrap();
    let wrong = a
        .ne(&c)
        .and(&put(&a, &before_a).ne(&put(&c, &before_c.not())));
    checker.feasible(&wrong).unwrap();
    let err = check(&wrong).unwrap_err();
    assert!(
        err.contains("Effects.antt") && err.contains("NoProofFound"),
        "{err}"
    );

    // Do not apply a rule for one common initial heap to distinct histories.
    let mut other = heap.clone();
    other.store(&c, &d);
    other.store(&a, &b);
    assert!(render(&left.ne(&other.array)).is_err());
}

#[test]
fn low_word_product_lemma_cannot_certify_a_changed_operand_or_a_high_word() {
    use super::super::certificate::{THEOREM, run_antt};
    let root = arena();
    let src = root.0.join("src");
    fs::create_dir(&src).unwrap();
    fs::write(
        src.join("Lib.antt"),
        "pub mod TranslationValidation\npub mod Product\n",
    )
    .unwrap();
    fs::write(src.join("TranslationValidation.antt"), THEOREM).unwrap();

    let a = Bv::var(8, "a");
    let b = Bv::var(8, "b");
    let full = a.sext(32).mul(&b.sext(32));
    let low = full.zext(64).trunc(32).trunc(8);
    let expected = a.mul(&b);
    let file = src.join("Product.antt");
    let correct = render(&low.ne(&expected)).unwrap();
    assert!(correct.contains("(product_low 256 16777216 "));
    assert!(correct.contains("grind product_low_eq"));
    fs::write(&file, correct).unwrap();
    run_antt(&root.0).unwrap();

    let high = full.extract(15, 8);
    let dropped = full.trunc(4).zext(16).trunc(8);
    for (word, uses_lemma) in [
        (a.sext(32).mul(&a.sext(32)).trunc(8), true),
        (high, false),
        (dropped, false),
    ] {
        let wrong = word.ne(&expected);
        let proof = render(&wrong).unwrap();
        // The four-bit cut must be retained even if evaluating that
        // inner four-bit result also uses the product lemma.
        assert_eq!(proof.contains("(product_low 256 "), uses_lemma);
        super::super::smt::Checker::default()
            .feasible(&wrong)
            .unwrap();
        fs::write(&file, proof).unwrap();
        let rejected = run_antt(&root.0).unwrap_err();
        assert!(
            rejected.contains("NoProofFound") && rejected.contains("Product.antt"),
            "{rejected}"
        );
    }
}
