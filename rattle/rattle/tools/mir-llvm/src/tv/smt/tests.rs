use super::*;
use crate::tv::contract::Spec;
use crate::tv::sym::{Param, Sig};

fn spec() -> Spec {
    Spec {
        id: 1,
        path: "small::f".to_owned(),
        sig: Sig {
            name: "f".to_owned(),
            params: vec![Param::Int {
                bits: 16,
                signed: false,
            }],
            ret: 16,
            signed: false,
        },
        comparisons: vec![],
        facts: Default::default(),
    }
}

fn batch(domain: bool, violation: bool) -> Checker {
    let mut check = Checker::pending();
    check.domain(&Bv::bool(domain), &[]).unwrap();
    for link in Link::ALL {
        check
            .at(Part::Compare(link), |c| {
                c.result(link.name(), &Bv::bool(violation))
            })
            .unwrap();
    }
    check
}

#[test]
fn publication_requires_both_independent_verdicts() {
    let f = spec();
    let checked = |c: Checker, verdict: Result<usize, String>| {
        discharge(&[(&f, c)], || verdict).map(Proof::verified)
    };
    assert_eq!(checked(batch(true, false), Ok(42)).unwrap(), 42);
    assert_eq!(
        checked(batch(true, false), Err("refused".into())).unwrap_err(),
        "refused"
    );
    let bad = checked(batch(true, true), Ok(42)).unwrap_err();
    assert!(bad.contains("translation counterexample"), "{bad}");
    let vacuous = checked(batch(false, false), Ok(42)).unwrap_err();
    assert!(vacuous.contains("inconsistent preconditions"), "{vacuous}");
    let mut empty = Checker::pending();
    assert!(discharge(&[], || Ok(42)).is_err());
    empty.feasible(&Bv::bool(true)).unwrap();
    assert!(checked(empty, Ok(42)).is_err());
    let mut incomplete = batch(true, false);
    incomplete.checked[1].native = None;
    assert!(
        checked(incomplete, Ok(42))
            .unwrap_err()
            .contains("missing term")
    );
}

#[test]
fn repeated_obligations_retain_both_stage_names() {
    let mut c = batch(true, false);
    c.at(Part::Compare(Link::Emit), |c| {
        c.exclude("next", &Bv::bool(false))
    })
    .unwrap();
    assert_eq!(c.checked.len(), 2);
    assert_eq!(c.checked[1].label, "mir-ir+ir-opt+opt-asm+next");
    assert_eq!(c.links().unwrap(), [vec![1], vec![1], vec![1]]);
    c.at(Part::Compare(Link::Emit), |c| {
        c.exclude("third", &Bv::bool(true))
    })
    .unwrap();
    assert_eq!(c.checked.len(), 3);
    let f = spec();
    let error = discharge(&[(&f, c)], || Ok(())).err().unwrap();
    assert!(
        error.contains("third: translation counterexample"),
        "{error}"
    );
}

#[test]
fn printer_checks_sorts_and_cannot_interpolate_identifiers() {
    let a = Bv::var(8, "x)\n(exit)");
    let b = Bv::var(16, "x)\n(exit)");
    assert!(query(&a).is_err());
    assert!(!query(&a.eqv(&a)).unwrap().contains("(exit)"));
    assert!(query(&a.zext(16).eqv(&b)).is_err());
}

#[test]
fn solver_error_or_extra_output_is_never_a_proof() {
    let q = |s: &str| {
        Obligation {
            label: "extra".into(),
            smt: s.to_owned(),
            expected: "unsat",
            native: None,
            unsupported: None,
            incomplete: None,
            parts: BTreeMap::new(),
        }
        .solve()
    };
    for bad in [
        "",
        "(assert false)\n(check-sat)\n(check-sat)\n",
        "(assert missing)\n(assert false)\n(check-sat)\n",
    ] {
        assert!(q(bad).is_err(), "{bad}");
    }
}

#[test]
fn a_witness_is_exactly_one_checked_word_per_requested_argument() {
    let args = [("a".to_string(), 2, 8), ("b".to_string(), 0, 16)];
    let read = |text| sample_values(text, &args, 3);
    assert_eq!(
        read("sat\n((a #x0a)\n (b #b0000000000001111))").unwrap(),
        [15, 0, 10]
    );
    for bad in [
        "unsat",
        "sat\n((a #x0a))",
        "sat ((a #x000a)(b #x000f))",
        "sat ((a #x+a)(b #x000f))",
        "sat ((a #x0a)(a #x000f))",
        "sat ((a #x0a)(b #x000f)) sat",
        "sat ((a #x0a extra)(b #x000f))",
        "sat ((a #x0a)(b #xzzzz))",
    ] {
        assert!(read(bad).is_err(), "{bad}");
    }
}

#[test]
fn no_comparison_can_be_elided_by_sharing_a_refutation() {
    for link in Link::ALL {
        let mut c = batch(true, false);
        let job = &mut c.checked[1];
        // Leave the label and the underlying proof unaltered.
        job.parts.remove(&Part::Compare(link));
        let failure = discharge(&[(&spec(), c)], || Ok(())).err().unwrap();
        assert!(failure.contains("missing TV result"), "{failure}");
        let mut c = batch(true, false);
        // Auxiliary lemmas or coverage checks alone cannot suffice.
        c.checked[1].parts.insert(Part::Compare(link), false);
        assert!(c.links().is_err());
    }
}

#[test]
fn induction_needs_every_lifted_width_on_both_endpoints() {
    let mut c = Checker::pending();
    c.domain(&Bv::bool(true), &[0]).unwrap();
    c.induction([vec![1], vec![1], vec![16, 1], vec![32, 16, 1]]);
    let required: Vec<_> = c.required.iter().copied().collect();
    assert_eq!(required.len(), 11);
    for (i, &part) in required.iter().enumerate() {
        let x = Bv::var(8, &format!("x{i}"));
        c.at(part, |c| {
            c.result("step", &x.eqv(&Bv::lit(8, 0)).and(&x.ne(&Bv::lit(8, 0))))
        })
        .unwrap();
    }
    assert_eq!(
        c.links().unwrap(),
        [
            vec![1, 2, 3, 4],
            vec![3, 4, 5, 6, 7],
            vec![5, 6, 7, 8, 9, 10, 11],
        ]
    );
    for (i, &part) in required.iter().enumerate() {
        c.checked[i + 1].parts.insert(part, false);
        let error = c.links().unwrap_err();
        assert!(error.contains(&format!("{part:?}")), "{error}");
        c.checked[i + 1].parts.insert(part, true);
    }
    assert!(c.at(Part::Compare(Link::Lower), |_| Ok(())).is_err());
    assert!(c.at(Part::Step(Stage::Ir, 8), |_| Ok(())).is_err());
}

#[test]
fn standalone_ir_cannot_authorize_a_mir_receipt() {
    let mut c = Checker::standalone();
    assert!(c.ir_links().is_err());
    c.domain(&Bv::bool(true), &[]).unwrap();
    assert!(c.at(Part::Compare(Link::Lower), |_| Ok(())).is_err());
    for link in [Link::Optimize, Link::Emit] {
        assert!(c.ir_links().is_err());
        c.at(Part::Compare(link), |c| {
            c.result(link.name(), &Bv::bool(false))
        })
        .unwrap();
    }
    assert_eq!(c.ir_links().unwrap(), [vec![1], vec![2]]);
    assert!(c.links().is_err());
    assert!(discharge(&[(&spec(), c)], || Ok(())).is_err());
    assert!(batch(true, false).ir_links().is_err());
}
