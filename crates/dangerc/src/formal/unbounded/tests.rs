use super::*;
use crate::formal::Severity;
use crate::{lexer, parser};

fn parse(src: &str) -> Program {
    parser::parse(lexer::lex(src).unwrap()).unwrap()
}

/// Each body once let a local stand for a value it no longer held, or a
/// word for a value another write had replaced.
#[test]
fn a_local_stands_only_for_the_value_it_holds() {
    let accepted = |body: &str, claim: &str, rest: &str| {
        let program = parse(&format!(
            "shared m: Mutex<u8> = Mutex::new(0); shared x: u8 = 1; shared y: u8 = 0; aux n: u8 = 0;
             fn same(w: u8) -> u8 {{ w }} fn next(w: u8) -> u8 {{ w + 1 }}
             proc a {{ lock g = m {{ {body} }} }} {rest} invariant claim: {claim};"
        ));
        let findings = analyze_with_smt("test", &program, Some(&lower_program(&program)), &[]);
        findings.iter().all(|f| f.severity == Severity::Pass)
    };
    for body in [
        "let mut v: u8 = load y; v = load x; store y = same(v);",
        "let mut v: u8 = load y; if v < 1 { v = load x; } store y = same(v);",
        "let mut v: u8 = load y; loop { store y = same(v); v = load x; }",
        "let mut v: u8 = load y; while v < 1 { v = load x; } store y = same(v);",
        "let mut v: u8 = load y; { v = load x; } store y = same(v);",
        "let v: u8 = load y; let w: u8 = load x; match w { v => { store y = same(v); } }",
        "let v: u8 = load y; for v in 1..3u8 { store y = same(v); }",
        "let v: u8 = load y; let w: u8 = v; let v: u8 = load x; let w: u8 = v; store y = same(w);",
        "let v: u8 = load y; let w: u8 = load x; store y = v + w;",
    ] {
        assert!(!accepted(body, "y == 0", ""), "{body}");
    }
    assert!(accepted("let mut v: u8 = load x; v = load y; store y = same(v);", "y == 0", ""));
    assert!(accepted("let v: u8 = load y; let w: u8 = v; let v: u8 = load x; store y = same(w);", "y == 0", ""));
    let raise = "let v: u8 = load y; store y = same(v);";
    assert!(accepted(raise, "y <= x", ""));
    assert!(!accepted(raise, "y != x", "proc b { store y = 3; store x = 0; }"));
    assert!(!accepted("let v: u8 = load y; store y = 2; store x = 0; store y = same(v);", "y != x", ""));
    assert!(!accepted("aux { n += 1; n += 1; }", "n != 2", ""));
    assert!(!accepted("let v: u8 = load y; store y = 14 / 7 % 4;", "y != 2", ""));
}

#[test]
fn refuses_unsupported_models_and_partial_token_matches() {
    for src in [
        "shared x: u8 = 0; proc p { fetch x += 1; }",
        "shared x: u8 = 0; proc p { fetch x += 1; } invariant bad: xx >= 0;",
        "shared x: u8 = 0; invariant bad: x >= 0 && false;",
        "shared x: u8 = 0; assumed invariant assumed_ok: x >= 0;",
        "shared x: u8 = 0; guarantees wrong: false; invariant bad: x >= 0;",
        "shared x: u8 = 0; requires assumption: true; invariant bad: x >= 0;",
        "shared x: u8 = 256; invariant bad: x >= 0;",
        "shared x: i8 = 0x80i8; invariant bad: x < 0;",
        "shared x: i8 = -129; invariant bad: x < 0;",
        "shared x: u8 = 0; invariant bad: x >= -1;",
        "shared x: u8 = 0; invariant bad: x >= 0i8;",
        "#[model(havoc)] shared x: u8 = 0; invariant bad: x >= 0;",
        "shared x: usize = 0; invariant bad: x >= 0;",
        "shared x: u8 = 0; proc p { fetch x += 2; store x = f(); } invariant bad: x >= 0;",
        "shared x: u8 = 0; proc p { let v = load x; store x = v; } invariant bad: x >= 0;",
        "shared x: u8 = 0; proc p { loop { f(); } } invariant bad: x >= 0;",
    ] {
        let program = parse(src);
        let findings = analyze_with_smt("test", &program, Some(&lower_program(&program)), &[]);
        assert!(!findings.is_empty());
        for finding in findings {
            assert_eq!(finding.severity, Severity::Error, "{src}");
            assert!(!finding.message.contains("z3"), "{src}: {}", finding.message);
        }
    }
}

#[test]
fn lowers_actual_predicate_and_all_writers_without_a_solver() {
    let program = parse(
        "
        shared x: i8 = -128;
        shared xx: u8 = 0;
        proc p {
            let mut old = load x;
            loop {
                old = fetch x += 1;
                fetch xx += 7;
                let prev = swap x = -2;
                cas_weak x: 3 => 4;
                store x = 5;
            }
        }
        invariant mask: (x & 0x7f) < 12;
    ",
    );
    let lowering = lower_program(&program).unwrap();
    let words = &lowering.words;
    let joints: &[Joint<'_>] = &lowering.joints;
    let goal = query_named(words, &lowering.pure_fns, joints, &program.invariants[0].expr, "inv").unwrap();
    assert!(goal.declarations.contains("(bvslt (bvand x (_ bv127 8)) (_ bv12 8))"));
    assert_eq!(goal.initial, "(= x (_ bv128 8))");
    for expected in [
        "(= y x)",
        "(= y (bvadd x (_ bv1 8)))",
        "(= y (_ bv254 8))",
        "(= y (ite (= x (_ bv3 8)) (_ bv4 8) x))",
        "(= y (_ bv5 8))",
    ] {
        assert!(goal.transition.contains(expected), "{}", goal.transition);
    }
    assert!(!goal.transition.contains("bv7 "));
}

#[test]
fn z3_checks_initial_state_closure_and_fixed_width_arithmetic() {
    if !crate::formal::live_z3() {
        eprintln!("z3 unavailable, skipping live solver cases");
        return;
    }
    for (ty, init, body, predicate, expected) in [
        ("u8", "0", "fetch x += 1;", "x > 7", "initial state"),
        ("u8", "0", "fetch x += 1;", "x == 0", "induction step"),
        ("u8", "0", "fetch x += 1;", "(x) <= (1)", "induction step"),
        ("i8", "127", "fetch x += 1;", "x >= 0", "induction step"),
        ("u8", "255", "fetch x += 1;", "x != 0", "induction step"),
        ("u8", "0", "fetch x -= 1;", "x <= 1", "induction step"),
        ("u8", "0", "fetch x += 2; store x = 1;", "x & 1 == 0", "induction step"),
        ("u8", "0", "swap x = 1;", "x == 0", "induction step"),
        ("u8", "0", "cas x: 0 => 1;", "x == 0", "induction step"),
        ("u8", "0", "cas_weak x: 1 => 2;", "x == 0", "proved inductive"),
        ("u64", "18446744073709551615", "", "0 < x", "proved inductive"),
        ("i8", "-128i8", "store x = -1;", "-1 >= x", "proved inductive"),
        ("u32", "0", "fetch x += 2; fetch x -= 4;", "(x & 1) == 0", "proved inductive"),
        ("u16", "2", "fetch x |= 4; fetch x &= 0xff; fetch x ^= 6;", "x & 1 == 0", "proved inductive"),
    ] {
        let src = format!("shared x: {ty} = {init}; proc p[i in 0..2] {{ {body} }} invariant test: {predicate};");
        let program = parse(&src);
        let findings = analyze_with_smt("test", &program, Some(&lower_program(&program)), &[]);
        assert_eq!(findings.len(), 1);
        let severity = if expected == "proved inductive" { Severity::Pass } else { Severity::Error };
        assert_eq!(findings[0].severity, severity, "{src}: {findings:?}");
        assert!(findings[0].message.contains(expected), "{src}: {findings:?}");
    }
}

#[test]
fn a_disjunction_of_same_word_comparisons_is_one_predicate() {
    let src = "shared x: u8 = 0; proc p { fetch x += 1; } invariant ok: x == 255 || x < 255;";
    let program = parse(src);
    let lowering = lower_program(&program).unwrap();
    let words = &lowering.words;
    let joints: &[Joint<'_>] = &lowering.joints;
    let goal = query_named(words, &lowering.pure_fns, joints, &program.invariants[0].expr, "inv").unwrap();
    assert!(
        goal.declarations
            .contains("(define-fun inv ((x (_ BitVec 8))) Bool (or (= x (_ bv255 8)) (bvult x (_ bv255 8))))"),
        "{}",
        goal.declarations
    );
    let refused = "shared x: u8 = 0; shared y: u8 = 0; proc p { } invariant bad: x == 0 || y == 0;";
    let program = parse(refused);
    let lowering = lower_program(&program).unwrap();
    let words = &lowering.words;
    let joints: &[Joint<'_>] = &lowering.joints;
    let reason = match query_named(words, &lowering.pure_fns, joints, &program.invariants[0].expr, "inv") {
        Err(reason) => reason,
        Ok(_) => panic!("a disjunction over two words must be refused"),
    };
    assert!(reason.contains("a disjunction must compare one word"), "{reason}");
}

#[test]
fn a_disjunction_is_proved_as_an_invariant_by_z3() {
    let src = "
        shared x: u8 = 0;
        proc p { loop { fetch x += 1; } }
        invariant wrap_or_below: x == 255 || x < 255;
    ";
    let program = parse(src);
    if !crate::formal::live_z3() {
        eprintln!("z3 unavailable, skipping live solver cases");
        return;
    }
    let findings = analyze_with_smt("test", &program, Some(&lower_program(&program)), &[]);
    assert_eq!(findings.len(), 1, "{findings:?}");
    assert_eq!(findings[0].severity, Severity::Pass, "{findings:?}");
}

#[test]
fn a_ghost_word_lowers_as_an_ordinary_word() {
    let src = "
        shared present: u8 = 0;
        aux rows_born: u64 = 0;
        proc p {
            let won = cas present: 0 => 1;
            if won.is_ok() {
                aux { rows_born += 1; }
            }
        }
        invariant counted: rows_born <= 2;
    ";
    let program = parse(src);
    let lowering = lower_program(&program).unwrap();
    let words = &lowering.words;
    let joints: &[Joint<'_>] = &lowering.joints;
    let goal = query_named(words, &lowering.pure_fns, joints, &program.invariants[0].expr, "inv").unwrap();
    assert_eq!(goal.initial, "(= x (_ bv0 64))");
    assert!(goal.transition.contains("(or (= y x) (= y (bvadd x (_ bv1 64))))"), "{}", goal.transition);
}

#[test]
fn an_inductive_ghost_law_is_proved_and_a_free_counter_refuted() {
    // `|=` only ever sets bits: the mask law survives every finite run.
    let src = "
        aux flags: u8 = 3;
        proc p { aux { flags |= 3; } }
        invariant low_bit_free: (flags & 3) == 3;
    ";
    // A ghost counter with a free `+=` increments past any fixed bound:
    // refuted exactly the way a shared word's counter would be.
    let refuted = "
        aux requests: u64 = 0;
        proc p { aux { requests += 1; } }
        invariant bounded: requests <= 3;
    ";
    for (src, expected) in [
        (&src, "proved inductive"),
        (&refuted, "induction step"),
    ] {
        let program = parse(src);
        if !crate::formal::live_z3() {
            eprintln!("z3 unavailable, skipping live solver cases");
            return;
        }
        let findings = analyze_with_smt("test", &program, Some(&lower_program(&program)), &[]);
        assert_eq!(findings.len(), 1, "{findings:?}");
        let severity = if expected == "proved inductive" { Severity::Pass } else { Severity::Error };
        assert_eq!(findings[0].severity, severity, "{src}: {findings:?}");
        assert!(findings[0].message.contains(expected), "{src}: {findings:?}");
    }
}

#[test]
fn a_mutex_region_model_lowers_and_proves() {
    // The lock's `use` and the Mutex word are region bookkeeping: the
    // invariant over a shared word proves through the region's ops.
    let src = "
        use std::sync::Mutex;
        shared x: u8 = 0;
        shared g: Mutex<()> = ();
        proc p {
            lock k = g {
                fetch x += 2; fetch x += 2;
            }
        }
        invariant even: (x & 1) == 0;
    ";
    if !crate::formal::live_z3() {
        eprintln!("z3 unavailable, skipping live solver cases");
        return;
    }
    let program = parse(src);
    let findings = analyze_with_smt("test", &program, Some(&lower_program(&program)), &[]);
    assert_eq!(findings.len(), 1, "{findings:?}");
    assert_eq!(findings[0].severity, Severity::Pass, "{findings:?}");
}

#[test]
fn a_mixed_conjunction_lowers_and_reports_the_fold() {
    // The group shape: `!(row == 1 && marker)` lowers; z3 carries the
    // mixed define-fun, but the folded update set admits both of the
    // model's conditional writes unconditionally, so the verdict reports
    // the over-approximation rather than the explorer's reach. This is
    // the engine's honest mixed-tier behavior.
    let src = "shared row: u64 = 0; shared marker: bool = false; proc p { cas row: 0 => 2; } invariant ok: !(row == 1 && marker);";
    if !crate::formal::live_z3() {
        eprintln!("z3 unavailable, skipping live solver cases");
        return;
    }
    let program = parse(src);
    let findings = analyze_with_smt("test", &program, Some(&lower_program(&program)), &[]);
    assert_eq!(findings.len(), 1, "{findings:?}");
    assert_eq!(findings[0].severity, Severity::Pass, "{findings:?}");
    assert!(findings[0].message.contains("proved inductive"), "{findings:?}");
}

#[test]
fn dbg_mixed_render() {
    let src = "shared a: bool = false; proc p { } invariant ok: !a;";
    let program = parse(src);
    let lowering = lower_program(&program).unwrap();
    let cap = query_named(&lowering.words, &lowering.pure_fns, &lowering.joints, &program.invariants[0].expr, "inv").unwrap();
    eprintln!("DBGDEF {} ||| {} ||| {} ||| {} ||| {}", cap.declarations, cap.initial, cap.transition, cap.inv_cur, cap.inv_next);
}

#[test]
fn a_relation_pair_spells_agree() {
    // The four spellings of one pair truth: the two true spellings
    // prove, the two spellings of the FALSE claim fail (the F1
    // regression certified a false invariant in the reversed
    // spelling). The write keeps the true claim's induction: `bb |= 1`
    // never lets the pair leave aa <= bb. Hold claim: `aa <= bb` /
    // `bb >= aa` with boot (0, 1). False claim: `aa >= bb` /
    // `bb <= aa` — true at boot but broken after the joint write.
    for (src, expect_pass) in [
        ("shared aa: u8 = 0; shared bb: u8 = 1; proc p { fetch bb |= 1; } invariant good: aa <= bb;", true),
        ("shared aa: u8 = 0; shared bb: u8 = 1; proc p { fetch bb |= 1; } invariant good: bb >= aa;", true),
        ("shared aa: u8 = 0; shared bb: u8 = 0; proc p { fetch bb |= 1; } invariant bad: aa >= bb;", false),
        ("shared aa: u8 = 0; shared bb: u8 = 0; proc p { fetch bb |= 1; } invariant bad: bb <= aa;", false),
    ] {
        if !crate::formal::live_z3() {
            eprintln!("z3 unavailable, skipping live solver cases");
            return;
        }
        let program = parse(src);
        let findings = analyze_with_smt("test", &program, Some(&lower_program(&program)), &[]);
        assert_eq!(findings.len(), 1, "{src}: {findings:?}");
        let severity = if expect_pass { Severity::Pass } else { Severity::Error };
        assert_eq!(findings[0].severity, severity, "{src}: {findings:?}");
    }
}

#[test]
fn a_mixed_bang_on_one_comparison_negates_once() {
    // Two bangs at two levels: the inner `!` negates the inner
    // comparison through the mirror (`b < 1` renders `b >= 1`), and
    // the group `!` folds the body into the or-of-nots. The
    // operand-swap read rendered `b > 1` here — the strictness fell
    // out of the negation.
    let src = "shared a: u8 = 0; shared b: u8 = 0; proc p { fetch a += 1; } invariant ok: !(a > 0 && !(b < 1));";
    let program = parse(src);
    let lowering = lower_program(&program).unwrap();
    let cap = query_named(&lowering.words, &lowering.pure_fns, &lowering.joints, &program.invariants[0].expr, "inv").unwrap();
    assert!(cap.declarations.contains("(not (bvugt x0 (_ bv0 8)))"), "{}", cap.declarations);
    assert!(cap.declarations.contains("(not (bvuge x1 (_ bv1 8)))"), "{}", cap.declarations);
    assert!(!cap.declarations.contains("bvugt x1"), "{}", cap.declarations);
}

#[test]
fn the_mixed_per_part_bang_polarity_matches_the_truth() {
    // `!(a > 0 && !(b < 1))` reads `a == 0 || b < 1`: the truth
    // proves over the model's steps, and the false base refuses —
    // the swapped-read negation certified the false one instead.
    for (src, expect_pass) in [
        ("shared a: u8 = 0; shared b: u8 = 0; proc p { } invariant ok: !(a > 0 && !(b < 1));", true),
        ("shared a: u8 = 1; shared b: u8 = 1; proc p { fetch a += 1; } invariant bad: !(a > 0 && !(b < 1));", false),
    ] {
        if !crate::formal::live_z3() {
            eprintln!("z3 unavailable, skipping live solver cases");
            return;
        }
        let program = parse(src);
        let findings = analyze_with_smt("test", &program, Some(&lower_program(&program)), &[]);
        assert_eq!(findings.len(), 1, "{src}: {findings:?}");
        let severity = if expect_pass { Severity::Pass } else { Severity::Error };
        assert_eq!(findings[0].severity, severity, "{src}: {findings:?}");
    }
}

#[test]
fn the_mixed_bool_polarity_matches_the_truth() {
    // `!(a == 1 && b)` with both true is FALSE at t=0 and must refuse
    // the base case (the F3 regression rendered the bare bool's
    // negation to its own inverse and certified a proof inside the
    // mixed proposal's... the polarity fell to the identity reading).
    for (src, expect_pass) in [
        ("shared a: bool = false; shared b: bool = false; proc p { } invariant ok: !(a && b);", true),
        ("shared a: bool = true; shared b: bool = true; proc p { } invariant bad: !(a && b);", false),
    ] {
        if !crate::formal::live_z3() {
            eprintln!("z3 unavailable, skipping live solver cases");
            return;
        }
        let program = parse(src);
        let findings = analyze_with_smt("test", &program, Some(&lower_program(&program)), &[]);
        assert_eq!(findings.len(), 1, "{src}: {findings:?}");
        let severity = if expect_pass { Severity::Pass } else { Severity::Error };
        assert_eq!(findings[0].severity, severity, "{src}: {findings:?}");
    }
}

#[test]
fn a_bool_negation_bakes_a_bare_negated_bool() {
    // `!(a == 1)`-families: a negated bare bool on the navy group.
    for (src, expect_pass) in [
        ("shared a: bool = false; proc p { } invariant ok: !a;", true),
        ("shared a: bool = true; proc p { } invariant bad: !a;", false),
        ("shared a: bool = true; proc p { } invariant ok: a;", true),
        ("shared a: bool = false; proc p { } invariant bad: a;", false),
    ] {
        if !crate::formal::live_z3() {
            eprintln!("z3 unavailable, skipping live solver cases");
            return;
        }
        let program = parse(src);
        let findings = analyze_with_smt("test", &program, Some(&lower_program(&program)), &[]);
        assert_eq!(findings.len(), 1, "{src}: {findings:?}");
        let severity = if expect_pass { Severity::Pass } else { Severity::Error };
        assert_eq!(findings[0].severity, severity, "{src}: {findings:?}");
    }
}

#[test]
fn a_variant_gate_scopes_the_induction_to_the_selected_branches() {
    // The base selection folds the else arm: the invariant is proved
    // inductively. Selecting the amputating variant folds the then arm
    // instead, and z3 reports the break the run can now reach.
    let src = "
        shared row: u8 = 0;
        variant amputate;
        proc w { if amputate { store row = 9; } else { cas row: 0 => 1; } }
        invariant closed: row <= 3;
    ";
    if !crate::formal::live_z3() {
        eprintln!("z3 unavailable, skipping live solver cases");
        return;
    }
    let program = parse(src);
    let base = analyze_with_smt("test", &program, Some(&lower_program_with_variants(&program, &[])), &[]);
    assert_eq!(base.len(), 1, "{base:?}");
    assert_eq!(base[0].severity, Severity::Pass, "{base:?}");
    assert!(base[0].message.contains("proved inductive"), "{base:?}");
    let amputated = analyze_with_smt(
        "test",
        &program,
        Some(&lower_program_with_variants(&program, &["amputate".to_owned()])), &[],
    );
    assert_eq!(amputated.len(), 1, "{amputated:?}");
    assert_eq!(amputated[0].severity, Severity::Error, "{amputated:?}");
    assert!(amputated[0].message.contains("induction step"), "{amputated:?}");
}

#[test]
fn a_relational_low_binds_two_words_into_one_define_fun() {
    let src = "
        aux a: u8 = 0;
        aux b: u8 = 0;
        proc p { aux { a += 1; b += 1; } }
        invariant synced: a == b;
    ";
    let program = parse(src);
    let lowering = lower_program(&program).unwrap();
    let goal = query_named(&lowering.words, &lowering.pure_fns, &lowering.joints, &program.invariants[0].expr, "inv").unwrap();
    assert!(
        goal.declarations
            .contains("(define-fun inv ((x0 (_ BitVec 8)) (x1 (_ BitVec 8))) Bool (= x0 x1))"),
        "{}",
        goal.declarations
    );
    // The aux block is one statement, so both counters move in one
    // joint step; every other step stutters the pair.
    assert!(goal.transition.contains("(and (= y0 (bvadd x0 (_ bv1 8))) (= y1 (bvadd x1 (_ bv1 8))))"), "{}", goal.transition);
    assert!(goal.transition.contains("(and (= y0 x0) (= y1 x1))"), "{}", goal.transition);
    assert!(goal.initial.contains("(and (= x0 (_ bv0 8)) (= x1 (_ bv0 8)))"));
    assert_eq!(goal.inv_cur, "(inv x0 x1)");
}

#[test]
fn a_paired_ghost_law_is_proved_and_split_counters_are_refuted() {
    // The pair moves in one aux block: `a <= b` survives every finite
    // run, including both word's wrap.
    let pair = "
        aux a: u8 = 0;
        aux b: u8 = 0;
        proc p { aux { a += 1; b += 1; } }
        invariant synced: a == b;
    ";
    // Two blocks are two statements: the relational transition keeps
    // them apart, and the a-only step breaks the equality of the pair.
    let split = "
        aux a: u8 = 0;
        aux b: u8 = 0;
        proc p {
            aux { a += 1; }
            aux { b += 2; }
        }
        invariant keeps: a <= b;
    ";
    for (src, expected) in [(&pair, "proved inductive"), (&split, "induction step")] {
        let program = parse(src);
        if !crate::formal::live_z3() {
            eprintln!("z3 unavailable, skipping live solver cases");
            return;
        }
        let findings =
            analyze_with_smt("test", &program, Some(&lower_program(&program)), &[]);
        assert_eq!(findings.len(), 1, "{findings:?}");
        let severity =
            if expected == "proved inductive" { Severity::Pass } else { Severity::Error };
        assert_eq!(findings[0].severity, severity, "{src}: {findings:?}");
        assert!(findings[0].message.contains(expected), "{src}: {findings:?}");
    }
}

#[test]
fn relational_disjunctions_and_mixed_groups_are_refused_or_kept() {
    // The two directions of one pair name the same obligation; the
    // canonical order flips the comparison, so both spellings lower.
    let src = "
        aux a: u8 = 0;
        aux b: u8 = 0;
        proc p { aux { a += 1; b += 1; } }
        invariant synced: a == b || b == a;
    ";
    let program = parse(src);
    if !crate::formal::live_z3() {
        eprintln!("z3 unavailable, skipping live solver cases");
        return;
    }
    let findings = analyze_with_smt("test", &program, Some(&lower_program(&program)), &[]);
    assert_eq!(findings.len(), 1, "{findings:?}");
    assert_eq!(findings[0].severity, Severity::Pass, "{findings:?}");
    assert!(findings[0].message.contains("proved inductive"), "{findings:?}");
}

#[test]
fn aux_blocks_outside_the_fragment_are_refused() {
    for src in [
        // a non-literal ghost value is not the accepted fragment
        "shared x: u8 = 0; aux d: u64 = 0; proc p { aux { d = x; } } invariant ok: d <= 1;",
        // a compound ghost value is not a flat literal update
        "aux d: u64 = 0; proc p { aux { d = d + 1; } } invariant ok: d <= 1;",
        // a branch with updates inside is not a flat literal block
        "aux d: u64 = 0; proc p { aux { if true { d += 1; } } } invariant ok: d <= 1;",
        // shared words are not ghost writable
        "shared x: u8 = 0; proc p { aux { x += 1; } } invariant ok: x <= 1;",
        // unknown names are refused like shared unknowns are
        "aux d: u64 = 0; proc p { aux { u += 1; } } invariant ok: d <= 1;",
        // arrays stay unsupported, as do unsupported widths
        "aux arr: [u64; 2] = |k| 0; proc p { aux { arr[0] += 1; } } invariant ok: arr[0] <= 1;",
        "aux wide: usize = 0; proc p { aux { wide += 1; } } invariant ok: wide <= 1;",
        // out-of-range literals fail the same literal rules
        "aux d: u8 = 0; proc p { aux { d += 256; } } invariant ok: d <= 1;",
    ] {
        let program = parse(src);
        let lowered = lower_program(&program);
        assert!(lowered.is_err(), "{src}");
        let findings = analyze_with_smt("test", &program, Some(&lowered), &[]);
        assert!(!findings.is_empty(), "{src}");
        for finding in findings {
            assert_eq!(finding.severity, Severity::Error, "{src}");
            assert!(!finding.message.contains("z3"), "{src}: {}", finding.message);
        }
    }
}

#[test]
fn splits_top_level_conjunctions_only() {
    for (src, expected) in [
        ("x & 1 == 0", 1),
        ("(x & 1) == 0 && y < 9", 2),
        ("a == 0 && b == 0 && c == 0", 3),
        ("(x == 0 && x < 9)", 1),
    ] {
        let tokens = crate::lexer::lex(src).unwrap();
        let parts = conjoined(&tokens);
        assert_eq!(parts.len(), expected, "{src}");
    }
}

#[test]
fn a_conjunction_is_one_obligation_per_conjunct() {
    let src = "
        shared x: u8 = 0;
        shared y: u8 = 0;
        proc p { fetch x += 2; fetch y += 2; }
        invariant both: (x & 1) == 0 && (y & 1) == 0;
    ";
    let program = parse(src);
    if !crate::formal::live_z3() {
        eprintln!("z3 unavailable, skipping live solver cases");
        return;
    }
    let findings = analyze_with_smt("test", &program, Some(&lower_program(&program)), &[]);
    assert_eq!(findings.len(), 1, "{findings:?}");
    assert_eq!(findings[0].severity, Severity::Pass, "{findings:?}");
    assert!(findings[0].message.contains("one solver session per conjunct"), "{findings:?}");
}

#[test]
fn a_failing_conjunct_names_its_position() {
    let src = "
        shared x: u8 = 0;
        shared y: u8 = 0;
        proc p { fetch x += 2; fetch y += 2; }
        invariant mixed: (x & 1) == 0 && y == 0;
    ";
    let program = parse(src);
    if !crate::formal::live_z3() {
        eprintln!("z3 unavailable, skipping live solver cases");
        return;
    }
    let findings = analyze_with_smt("test", &program, Some(&lower_program(&program)), &[]);
    assert_eq!(findings.len(), 1, "{findings:?}");
    assert_eq!(findings[0].severity, Severity::Error, "{findings:?}");
    assert!(findings[0].message.contains("conjunct 2"), "{findings:?}");
}
