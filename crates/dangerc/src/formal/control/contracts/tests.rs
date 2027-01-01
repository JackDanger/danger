use super::*;
use crate::ast::Only;
use crate::formal::control::solver::second::{self, Second};

static CVC5_LOCK: std::sync::Mutex<()> = std::sync::Mutex::new(());

fn parse_prog(src: &str) -> Program {
    crate::parser::parse(crate::lexer::lex(src).expect("lex")).expect("parse")
}

#[test]
fn fresh_handle_rejects_tombstone_and_input_comparisons() {
    let cases = [
        ("#[opaque(h)] fn gc(h: u64) -> bool { h == 7 }", false),
        ("#[opaque(h)] fn cover(snap: u64, h: u64) -> bool { h == snap }", false),
        ("#[opaque(h)] fn match_tombstone(h: u64) -> u64 { match h { 7 => 0, _ => h } }", false),
        ("#[opaque(h)] #[requires(mode != 0)] fn dead_cmp(mode: u64, h: u64) -> u64 { if mode == 0 { if h == 7 { return 0; } } h }", true),
        ("#[fresh(h)] fn legacy_gc(h: u64) -> bool { h == 7 }", false),
    ];
    for (src, should_prove) in cases {
        let report = verify("test", &parse_prog(src), &[]);
        assert_eq!(report.results.len(), 1, "{src}: {:?}", report.results);
        if should_prove {
            assert!(matches!(report.results[0].verdict, ContractVerdict::Proved { .. }), "{src}: {:?}", report.results);
        } else {
            assert!(
                matches!(report.results[0].verdict, ContractVerdict::Broken { kind: "fresh_handle", .. }),
                "{src}: {:?}",
                report.results
            );
        }
    }
}

#[test]
fn fresh_handle_rejects_overwriting_bound_input_and_allows_empty_slots() {
    let bad_arr = r#"
#[opaque(h)]
#[requires(slot < 4)]
fn bad_alloc(mut handles: [u64; 4], slot: usize, h: u64) -> [u64; 4] {
    handles[slot] = h;
    handles
}
"#;
    let r = verify("test", &parse_prog(bad_arr), &[]);
    assert!(matches!(r.results[0].verdict, ContractVerdict::Broken { kind: "fresh_handle", .. }), "{:?}", r.results);

    let ok_req = r#"
#[opaque(h)]
#[requires(slot < 4 && handles[slot] == 0)]
#[ensures(|r| r[slot] == h)]
fn ok_alloc(mut handles: [u64; 4], slot: usize, h: u64) -> [u64; 4] {
    handles[slot] = h;
    handles
}
"#;
    let r = verify("test", &parse_prog(ok_req), &[]);
    assert!(matches!(r.results[0].verdict, ContractVerdict::Proved { .. }), "{:?}", r.results);

    let ok_guard = r#"
#[opaque(h)]
#[requires(slot < 4)]
fn guarded_alloc(mut handles: [u64; 4], slot: usize, h: u64) -> [u64; 4] {
    if handles[slot] == 0 {
        handles[slot] = h;
    }
    handles
}
"#;
    let r = verify("test", &parse_prog(ok_guard), &[]);
    assert!(matches!(r.results[0].verdict, ContractVerdict::Proved { .. }), "{:?}", r.results);

    let bad_field = r#"
struct Slot { handle: u64 }
#[opaque(h)]
fn bad_slot(mut s: Slot, h: u64) -> Slot {
    s.handle = h;
    s
}
"#;
    let r = verify("test", &parse_prog(bad_field), &[]);
    assert!(matches!(r.results[0].verdict, ContractVerdict::Broken { kind: "fresh_handle", .. }), "{:?}", r.results);

    let ok_field = r#"
struct Slot { handle: u64 }
#[opaque(h)]
#[requires(s.handle == 0)]
fn ok_slot(mut s: Slot, h: u64) -> Slot {
    s.handle = h;
    s
}
"#;
    let r = verify("test", &parse_prog(ok_field), &[]);
    assert!(matches!(r.results[0].verdict, ContractVerdict::Proved { .. }), "{:?}", r.results);

    let ok_init = r#"
#[opaque(h)]
#[requires(slot < 4)]
fn fresh_init(slot: usize, h: u64) -> [u64; 4] {
    let mut out: [u64; 4] = [0; 4];
    out[slot] = h;
    out
}
"#;
    let r = verify("test", &parse_prog(ok_init), &[]);
    assert!(matches!(r.results[0].verdict, ContractVerdict::Proved { .. }), "{:?}", r.results);

    let bad_overwrite_param = r#"
#[opaque(h)]
fn overwrite_fresh(mut h: u64) -> u64 {
    h = 1;
    h
}
"#;
    let r = verify("test", &parse_prog(bad_overwrite_param), &[]);
    assert!(matches!(r.results[0].verdict, ContractVerdict::Broken { kind: "fresh_handle", .. }), "{:?}", r.results);
}

#[test]
fn valid_pure_contract_proved_by_z3_and_cvc5() {
    let src = r#"
#[requires(lo <= hi)]
#[ensures(|ret| ret >= lo && ret <= hi)]
#[ensures(|ret| !(x >= lo && x <= hi) || ret == x)]
fn clamp(x: u64, lo: u64, hi: u64) -> u64 {
    if x < lo {
        lo
    } else if x > hi {
        hi
    } else {
        x
    }
}

#[requires(a <= 1000)]
#[requires(b <= 1000)]
#[ensures(result == a + b && result <= 2000)]
fn safe_add(a: u64, b: u64) -> u64 {
    a + b
}
"#;
    let prog = parse_prog(src);
    let _guard = CVC5_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let cvc5 = Second::find("/tmp/cvc5").ok();
    if cvc5.is_some() {
        second::record();
    }
    let report = verify("test", &prog, &[]);
    assert_eq!(report.results.len(), 2);
    assert!(report.proved.contains("clamp"), "clamp should prove: {:?}", report.results);
    assert!(report.proved.contains("safe_add"), "safe_add should prove: {:?}", report.results);
    if let Some(second) = cvc5 {
        let replayed = second.replay();
        assert!(replayed.asked > 0, "cvc5 should replay at least one query");
        assert!(replayed.against.is_empty(), "cvc5 disagreed: {:?}", replayed.against);
        assert!(replayed.open.is_empty(), "cvc5 left queries open: {:?}", replayed.open);
    }
}

#[test]
fn invalid_postcondition_yields_concrete_counterexample() {
    let src = r#"
#[requires(x < 100)]
#[ensures(|ret| ret > x + 1)]
fn bump(x: u64) -> u64 {
    x + 1
}
"#;
    let prog = parse_prog(src);
    let report = verify("test", &prog, &[]);
    assert!(report.proved.is_empty());
    assert_eq!(report.results.len(), 1);
    match &report.results[0].verdict {
        ContractVerdict::Broken { kind, counterexample, .. } => {
            assert_eq!(*kind, "ensures");
            assert!(counterexample.contains("x ="), "expected concrete x in counterexample: {counterexample}");
            assert!(counterexample.contains("returns"), "expected concrete return value in counterexample: {counterexample}");
        }
        other => panic!("expected Broken ensures, got {other:?}"),
    }
}

#[test]
fn missing_precondition_catches_overflow() {
    let src = r#"
#[ensures(|ret| ret >= x)]
fn inc(x: u8) -> u8 {
    x + 1
}
"#;
    let prog = parse_prog(src);
    let report = verify("test", &prog, &[]);
    assert!(report.proved.is_empty());
    match &report.results[0].verdict {
        ContractVerdict::Broken { kind, counterexample, .. } => {
            assert_eq!(*kind, "overflow");
            assert!(counterexample.contains("x = 255"), "expected x = 255 overflow counterexample: {counterexample}");
        }
        other => panic!("expected Broken overflow, got {other:?}"),
    }
}

#[test]
fn callee_precondition_violation_caught_at_call_site() {
    let src = r#"
#[requires(d != 0)]
#[ensures(|r| r <= n)]
fn safe_div(n: u64, d: u64) -> u64 {
    n / d
}

#[ensures(|r| r <= n)]
fn bad_caller(n: u64, d: u64) -> u64 {
    safe_div(n, d)
}
"#;
    let prog = parse_prog(src);
    let report = verify("test", &prog, &[]);
    assert!(report.proved.contains("safe_div"));
    assert!(!report.proved.contains("bad_caller"));
    let caller = report.results.iter().find(|r| r.name == "bad_caller").unwrap();
    match &caller.verdict {
        ContractVerdict::Broken { kind, counterexample, .. } => {
            assert_eq!(*kind, "precondition");
            assert!(counterexample.contains("d = 0"), "expected d = 0 counterexample: {counterexample}");
        }
        other => panic!("expected Broken precondition, got {other:?}"),
    }
}

#[test]
fn recursive_decreases_and_inductive_ensures_prove() {
    let src = r#"
#[requires(n <= 100)]
#[decreases(n)]
#[ensures(|r| r <= n * 2)]
fn double_rec(n: u64) -> u64 {
    if n == 0 {
        0
    } else {
        2 + double_rec(n - 1)
    }
}
"#;
    let prog = parse_prog(src);
    let report = verify("test", &prog, &[]);
    assert!(report.proved.contains("double_rec"), "recursive contract should prove: {:?}", report.results);
}

#[test]
fn modular_composition_in_dg_process_uses_proved_summary() {
    let src = r#"
#[requires(n <= 10)]
#[decreases(n)]
#[ensures(|r| r <= n * 2)]
fn bounded_rec(n: u64) -> u64 {
    if n == 0 {
        0
    } else {
        2 + bounded_rec(n - 1)
    }
}

shared val: u64 = 0;

proc worker {
    let x: u64 = load val;
    if x <= 10 {
        let y: u64 = bounded_rec(x);
        store val = y;
    }
}

invariant bounded: val <= 20;
"#;
    let prog = parse_prog(src);
    let (findings, _) = super::super::settle("test", std::path::Path::new(""), &prog, &[], Vec::new(), false, false);
    assert!(
        findings.iter().any(|f| f.certificate.as_ref().is_some_and(|c| c.invariant == "contract::bounded_rec")),
        "expected contract::bounded_rec certificate: {findings:?}"
    );
    assert!(
        findings.iter().any(|f| f.certificate.as_ref().is_some_and(|c| c.invariant == "bounded")),
        "expected invariant `bounded` proved via modular contract summary: {findings:?}"
    );
}

#[test]
fn native_and_model_codegen_strip_contract_attributes() {
    let src = r#"
#[requires(x < 100)]
#[ensures(|ret| ret == x + 1)]
#[decreases(x)]
pub fn bump(x: u64) -> u64 {
    x + 1
}
"#;
    let prog = parse_prog(src);
    let native_rs = crate::gen::rust_items(&prog, Only::Native);
    let model_rs = crate::gen::rust_items(&prog, Only::Model);
    let fns_rs = crate::gen::functions(&prog).expect("functions");
    for out in [&native_rs, &model_rs, &fns_rs] {
        assert!(!out.contains("requires"), "contract attrs must be stripped:\n{out}");
        assert!(!out.contains("ensures"), "contract attrs must be stripped:\n{out}");
        assert!(!out.contains("decreases"), "contract attrs must be stripped:\n{out}");
        assert!(out.contains("pub fn bump"), "function body must remain:\n{out}");
    }
    let stripped = strip_contract_attrs(src).expect("should strip raw .rs");
    assert!(!stripped.contains("requires"));
    assert!(!stripped.contains("ensures"));
    assert!(!stripped.contains("decreases"));
    assert_eq!(stripped.lines().count(), src.lines().count(), "line numbers must be preserved");
}

#[test]
fn audit_detects_redundant_requires_and_tautological_ensures() {
    let src = r#"
#[requires(x < 100)]
#[requires(y < 50)]
#[ensures(|ret| ret == x + 1)]
fn bump_with_extra_req(x: u64, y: u64) -> u64 {
    x + 1
}

#[ensures(|ret| ret == ret)]
fn trivial_ensures(x: u64) -> u64 {
    x
}
"#;
    let prog = parse_prog(src);
    let audits = audit(&prog, &[]);
    assert!(
        audits.iter().any(|a| a.fn_name == "bump_with_extra_req"
            && a.clause_kind == "requires"
            && a.expr.contains("y")
            && a.status == ContractAuditStatus::Redundant),
        "expected redundant requires(y < 50): {audits:?}"
    );
    assert!(
        audits.iter().any(|a| a.fn_name == "bump_with_extra_req"
            && a.clause_kind == "requires"
            && a.expr.contains("x")
            && a.status == ContractAuditStatus::LoadBearing),
        "expected load-bearing requires(x < 100): {audits:?}"
    );
    assert!(
        audits.iter().any(|a| a.fn_name == "trivial_ensures"
            && a.clause_kind == "ensures"
            && a.status == ContractAuditStatus::Tautological),
        "expected tautological ensures: {audits:?}"
    );
}

#[test]
fn antt_proof_fallback_passes_zero_axiom_and_enables_dg_summary() {
    let dir = std::env::temp_dir().join(format!(
        "danger-antt-bridge-ok-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("mkdir");
    let antt_file = dir.join("HeapClamp.antt");
    std::fs::write(
        &antt_file,
        "from Prim.Native.Nat use ℕ\nfrom std.Path use refl, ◌≡◌\n\npub heap_clamp_ok : (x : ℕ) → x ≡ x\nheap_clamp_ok x = refl\n",
    )
    .expect("write antt");
    let dg_path = dir.join("model.dg");
    let src = r#"
#[requires(x <= 100)]
#[ensures(|r| r <= 10)]
#[antt_proof("HeapClamp.antt::heap_clamp_ok")]
fn heap_clamp(x: u64) -> u64 {
    let boxed = Box::new(x);
    if *boxed > 10 { 10 } else { *boxed }
}

shared out: u64 = 0;

proc worker {
    let v: u64 = load out;
    if v <= 100 {
        let c: u64 = heap_clamp(v);
        store out = c;
    }
}

invariant bounded_out: out <= 10;
"#;
    let prog = parse_prog(src);
    let (findings, _) = super::super::settle("test", &dg_path, &prog, &[], Vec::new(), false, false);
    let _ = std::fs::remove_dir_all(&dir);

    let cert_finding = findings
        .iter()
        .find(|f| f.certificate.as_ref().is_some_and(|c| c.invariant == "contract::heap_clamp"))
        .unwrap_or_else(|| panic!("expected contract::heap_clamp pass certificate: {findings:?}"));
    assert!(
        cert_finding.message.contains("proved via AnTT (0 axioms, 0 holes"),
        "unexpected AnTT certificate message: {}",
        cert_finding.message
    );
    assert!(
        findings.iter().any(|f| f.certificate.as_ref().is_some_and(|c| c.invariant == "bounded_out")),
        "expected invariant `bounded_out` proved via AnTT-backed modular summary: {findings:?}"
    );
}

#[test]
fn antt_proof_fallback_rejects_axiom_hole_unproved_and_missing_theorem() {
    let dir = std::env::temp_dir().join(format!(
        "danger-antt-bridge-bad-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("mkdir");
    let rs_path = dir.join("bad.rs");

    // 1. Admitted `axiom` must FAIL.
    std::fs::write(
        dir.join("WithAxiom.antt"),
        "from std.Bool use Bool, true\naxiom cheat : Bool\npub ok_thm : Bool\nok_thm = true\n",
    )
    .expect("write axiom");
    let prog_axiom = parse_prog(
        r#"
#[ensures(|r| r == x)]
#[antt_proof("WithAxiom.antt::ok_thm")]
fn f_axiom(x: u64) -> u64 { x.leading_ones() }
"#,
    );
    let r_axiom = verify_at("bad", &rs_path, &prog_axiom, &[]);
    assert!(r_axiom.proved.is_empty(), "axiom proof must fail: {:?}", r_axiom.results);
    assert!(matches!(
        &r_axiom.results[0].verdict,
        ContractVerdict::Broken { kind: "antt_proof", reason, .. } if reason.contains("axiom")
    ));

    // 2. `?` proof hole must FAIL.
    std::fs::write(
        dir.join("WithHole.antt"),
        "from std.Bool use Bool\npub hole_thm : Bool\nhole_thm = ?\n",
    )
    .expect("write hole");
    let prog_hole = parse_prog(
        r#"
#[ensures(|r| r == x)]
#[antt_proof("WithHole.antt::hole_thm")]
fn f_hole(x: u64) -> u64 { x.leading_ones() }
"#,
    );
    let r_hole = verify_at("bad", &rs_path, &prog_hole, &[]);
    assert!(r_hole.proved.is_empty(), "hole proof must fail: {:?}", r_hole.results);
    assert!(matches!(
        &r_hole.results[0].verdict,
        ContractVerdict::Broken { kind: "antt_proof", reason, .. } if reason.contains("hole")
    ));

    // 3. `unproved` marker must FAIL.
    std::fs::write(
        dir.join("WithUnproved.antt"),
        "from std.Bool use Bool, true\npub unproved_thm : Bool\nunproved_thm = true\n-- marker below\nunproved\n",
    )
    .expect("write unproved");
    let prog_unproved = parse_prog(
        r#"
#[ensures(|r| r == x)]
#[antt_proof("WithUnproved.antt::unproved_thm")]
fn f_unproved(x: u64) -> u64 { x.leading_ones() }
"#,
    );
    let r_unproved = verify_at("bad", &rs_path, &prog_unproved, &[]);
    assert!(r_unproved.proved.is_empty(), "unproved proof must fail: {:?}", r_unproved.results);
    assert!(matches!(
        &r_unproved.results[0].verdict,
        ContractVerdict::Broken { kind: "antt_proof", reason, .. } if reason.contains("unproved")
    ));

    // 4. Missing theorem name must FAIL.
    std::fs::write(
        dir.join("Clean.antt"),
        "from std.Bool use Bool, true\npub existing_thm : Bool\nexisting_thm = true\n",
    )
    .expect("write clean");
    let prog_missing = parse_prog(
        r#"
#[ensures(|r| r == x)]
#[antt_proof("Clean.antt::nonexistent_thm")]
fn f_missing(x: u64) -> u64 { x.leading_ones() }
"#,
    );
    let r_missing = verify_at("bad", &rs_path, &prog_missing, &[]);
    assert!(r_missing.proved.is_empty(), "missing theorem must fail: {:?}", r_missing.results);
    assert!(matches!(
        &r_missing.results[0].verdict,
        ContractVerdict::Broken { kind: "antt_proof", reason, .. } if reason.contains("not declared")
    ));

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn antt_proof_attr_is_stripped_in_codegen_and_raw_source() {
    let src = r#"
#[requires(x < 10)]
#[ensures(|r| r <= 10)]
#[antt_proof("Proof.antt::thm")]
pub fn f(x: u64) -> u64 {
    unsafe { x }
}
"#;
    let prog = parse_prog(src);
    let native_rs = crate::gen::rust_items(&prog, Only::Native);
    assert!(!native_rs.contains("antt_proof"), "antt_proof must be stripped:\n{native_rs}");
    assert!(native_rs.contains("pub fn f"), "fn body must remain:\n{native_rs}");
    let stripped = strip_contract_attrs(src).expect("should strip");
    assert!(!stripped.contains("antt_proof"));
    assert_eq!(stripped.lines().count(), src.lines().count());
}

#[test]
fn mut_ref_old_and_modular_summary_prove_with_z3_and_cvc5() {
    let src = r#"
#[requires(*x < 100)]
#[ensures(*x == old(*x) + 1)]
fn inc(x: &mut u64) {
    *x += 1;
}

#[requires(*x < 99)]
#[ensures(*x == old(*x) + 2)]
fn inc_twice(x: &mut u64) {
    inc(x);
    inc(x);
}
"#;
    let prog = parse_prog(src);
    let _guard = CVC5_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let cvc5 = Second::find("/tmp/cvc5").ok();
    if cvc5.is_some() {
        second::record();
    }
    let report = verify("test", &prog, &[]);
    assert!(report.proved.contains("inc"), "inc should prove: {:?}", report.results);
    assert!(report.proved.contains("inc_twice"), "inc_twice should prove via modular &mut summary: {:?}", report.results);
    if let Some(second) = cvc5 {
        let replayed = second.replay();
        assert!(replayed.asked > 0, "cvc5 should replay at least one query");
        assert!(replayed.against.is_empty(), "cvc5 disagreed: {:?}", replayed.against);
        assert!(replayed.open.is_empty(), "cvc5 left queries open: {:?}", replayed.open);
    }
}

#[test]
fn broken_mut_ref_postcondition_and_precondition_yield_counterexamples() {
    let src = r#"
#[requires(*x < 100)]
#[ensures(*x == old(*x) + 1)]
fn bad_inc(x: &mut u64) {
    *x += 2;
}

#[requires(*x < 100)]
#[ensures(*x == old(*x) + 1)]
fn good_inc(x: &mut u64) {
    *x += 1;
}

#[requires(*x < 100)]
#[ensures(*x == old(*x) + 2)]
fn bad_caller(x: &mut u64) {
    good_inc(x);
    good_inc(x);
}
"#;
    let prog = parse_prog(src);
    let report = verify("test", &prog, &[]);
    assert!(report.proved.contains("good_inc"));
    let bad = report.results.iter().find(|r| r.name == "bad_inc").unwrap();
    match &bad.verdict {
        ContractVerdict::Broken { kind, counterexample, .. } => {
            assert_eq!(*kind, "ensures");
            assert!(counterexample.contains("x ="), "expected input x in cex: {counterexample}");
            assert!(counterexample.contains("after: *x ="), "expected post *x in cex: {counterexample}");
        }
        other => panic!("expected Broken ensures for bad_inc, got {other:?}"),
    }
    let caller = report.results.iter().find(|r| r.name == "bad_caller").unwrap();
    match &caller.verdict {
        ContractVerdict::Broken { kind, counterexample, .. } => {
            assert_eq!(*kind, "precondition");
            assert!(counterexample.contains("x = 99"), "expected x = 99 in cex: {counterexample}");
        }
        other => panic!("expected Broken precondition for bad_caller, got {other:?}"),
    }
}

#[test]
fn mutable_u8_slice_write_preserves_length_and_other_elements() {
    let program = parse_prog(r#"
#[ensures(a.len() == old(a.len()))]
#[ensures(i >= a.len() || a[i] == v)]
#[ensures(j >= a.len() || j == i || a[j] == old(a[j]))]
#[ensures(i == 0 || i >= a.len() || a[0] == old(a[0]))]
fn write_byte(a: &mut [u8], i: usize, v: u8, j: usize) {
    if i < a.len() {
        a[i] = v;
    }
}

#[ensures(a.len() == old(a.len()))]
#[ensures(i >= a.len() || a[i] == v)]
fn write_byte_oob(a: &mut [u8], i: usize, v: u8) {
    if i > a.len() {
        return;
    }
    a[i] = v;
}

#[ensures(a.len() == old(a.len()))]
#[ensures(i >= a.len() || a[i] == v)]
#[ensures(j >= a.len() || j == i || a[j] == old(a[j]))]
fn write_byte_clobbers(a: &mut [u8], i: usize, v: u8, j: usize) {
    if i < a.len() {
        a[i] = v;
        a[0] = 0;
    }
}
"#);
    let report = verify("slice-write", &program, &[]);
    assert!(report.proved.contains("write_byte"), "{:?}", report.results);
    assert!(
        report.results.iter().any(|r| r.name == "write_byte_oob" && matches!(r.verdict, ContractVerdict::Broken { kind: "panic", .. })),
        "{:?}",
        report.results
    );
    assert!(
        report.results.iter().any(|r| r.name == "write_byte_clobbers" && matches!(r.verdict, ContractVerdict::Broken { .. })),
        "{:?}",
        report.results
    );
}

#[test]
fn mutable_slice_writes_require_the_destination_length() {
    let program = parse_prog(r#"
#[requires(i < a.len())]
#[ensures(a[i] == v)]
#[ensures(i == 0 || a[0] == old(a[0]))]
fn put(a: &mut [u64], i: usize, v: u64) { a[i] = v; }

#[requires(i <= a.len())]
#[ensures(a[i] == v)]
fn past(a: &mut [u64], i: usize, v: u64) { a[i] = v; }
"#);
    let report = verify("slice", &program, &[]);
    assert!(report.proved.contains("put"), "{:?}", report.results);
    assert!(report.results.iter().any(|r| r.name == "past" &&
        matches!(r.verdict, ContractVerdict::Broken { kind: "panic", .. })), "{:?}", report.results);
}

#[test]
fn mut_array_and_shared_array_contracts_prove_and_catch_oob() {
    let src = r#"
#[requires(i < 4)]
#[ensures(a[i] == v)]
#[ensures(i == 0 || a[0] == old(a[0]))]
fn set_elem(a: &mut [u64; 4], i: usize, v: u64) {
    a[i] = v;
}

#[requires(i < 4)]
#[ensures(|r| r == a[i])]
fn get_elem(a: &[u64; 4], i: usize) -> u64 {
    a[i]
}

#[ensures(a[i] == v)]
fn set_oob(a: &mut [u64; 4], i: usize, v: u64) {
    a[i] = v;
}
"#;
    let prog = parse_prog(src);
    let _guard = CVC5_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let cvc5 = Second::find("/tmp/cvc5").ok();
    if cvc5.is_some() {
        second::record();
    }
    let report = verify("test", &prog, &[]);
    assert!(report.proved.contains("set_elem"), "set_elem should prove: {:?}", report.results);
    assert!(report.proved.contains("get_elem"), "get_elem should prove: {:?}", report.results);
    let oob = report.results.iter().find(|r| r.name == "set_oob").unwrap();
    match &oob.verdict {
        ContractVerdict::Broken { kind, counterexample, .. } => {
            assert_eq!(*kind, "panic");
            assert!(counterexample.contains("i ="), "expected concrete i in cex: {counterexample}");
        }
        other => panic!("expected Broken panic for set_oob, got {other:?}"),
    }
    if let Some(second) = cvc5 {
        let replayed = second.replay();
        assert!(replayed.asked > 0, "cvc5 should replay at least one query");
        assert!(replayed.against.is_empty(), "cvc5 disagreed: {:?}", replayed.against);
        assert!(replayed.open.is_empty(), "cvc5 left queries open: {:?}", replayed.open);
    }
}

#[test]
fn while_and_loop_invariants_with_decreases_prove_over_unbounded_n_with_cvc5() {
    let src = r#"
#[requires(n <= 1000000)]
#[ensures(|ret| ret == n)]
fn count_while(n: u64) -> u64 {
    let mut i: u64 = 0;
    #[invariant(i <= n)]
    #[decreases(n - i)]
    while i < n {
        i += 1;
    }
    i
}

#[requires(n <= 1000000)]
#[ensures(|ret| ret == n)]
fn count_loop(n: u64) -> u64 {
    let mut i: u64 = 0;
    #[invariant(i <= n)]
    #[decreases(n - i)]
    loop {
        if i == n {
            break;
        }
        i += 1;
    }
    i
}
"#;
    let prog = parse_prog(src);
    let _guard = CVC5_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let cvc5 = Second::find("/tmp/cvc5").ok();
    if cvc5.is_some() {
        second::record();
    }
    let report = verify("test", &prog, &[]);
    assert!(report.proved.contains("count_while"), "count_while should prove: {:?}", report.results);
    assert!(report.proved.contains("count_loop"), "count_loop should prove: {:?}", report.results);
    if let Some(second) = cvc5 {
        let replayed = second.replay();
        assert!(replayed.asked > 0, "cvc5 should replay at least one query");
        assert!(replayed.against.is_empty(), "cvc5 disagreed: {:?}", replayed.against);
        assert!(replayed.open.is_empty(), "cvc5 left queries open: {:?}", replayed.open);
    }
}

#[test]
fn inferred_loop_bounds_and_equalities_survive_houdini_and_replay() {
    let prog = parse_prog(r#"
#[ensures(|ret| ret == n)]
fn count(n: u64) -> u64 {
    let mut i: u64 = 0;
    let mut j: u64 = 0;
    let mut k: u64 = 0;
    while i != n { i += 1; j += 1; k = 0; }
    j
}

#[ensures(|ret| ret == 0)]
fn drain(n: u64) -> u64 {
    let mut left: u64 = n;
    while left > 0 { left -= 1; }
    left
}

#[requires(n <= u64::MAX / 2)]
#[ensures(|result| result == 2 * n)]
fn double(n: u64) -> u64 {
    let mut i: u64 = 0;
    let mut j: u64 = 0;
    while i < n { i += 1; j += 2; }
    j
}
"#);
    let _guard = CVC5_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let cvc5 = Second::find("/tmp/cvc5").ok();
    if cvc5.is_some() {
        second::record();
    }
    let report = verify("test", &prog, &[]);
    assert_eq!(report.proved.len(), 3, "{:?}", report.results);
    let count = report.results.iter().find(|r| r.name == "count").unwrap();
    let ContractVerdict::Proved { inferred, .. } = &count.verdict else { unreachable!() };
    // The opposite bound fails on entry and k == i fails on the back edge.
    assert_eq!(inferred.len(), 2, "{inferred:?}");
    assert!(inferred.iter().any(|(_, i)| i == "i <= n"));
    assert!(inferred.iter().any(|(_, i)| i == "j == i"));
    let double = report.results.iter().find(|r| r.name == "double").unwrap();
    let ContractVerdict::Proved { inferred, .. } = &double.verdict else { unreachable!() };
    assert!(inferred.iter().any(|(_, i)| i == "i <= 9223372036854775807 && j == i * 2"), "{inferred:?}");
    if let Some(second) = cvc5 {
        let replayed = second.replay();
        assert!(replayed.asked > 0);
        assert!(replayed.against.is_empty(), "{:?}", replayed.against);
        assert!(replayed.open.is_empty(), "{:?}", replayed.open);
    }
}

#[test]
fn inferred_loop_handles_offsets_and_prunes_unneeded_relations() {
    let prog = parse_prog(r#"
#[requires(n <= u64::MAX / 2)]
#[ensures(|result| result == 2 * n + 1)]
fn odd(n: u64) -> u64 {
    let mut i: u64 = 0;
    let mut j: u64 = 1;
    let mut copy: u64 = 0;
    while i < n { i += 1; j += 2; copy = i; }
    j
}

#[requires(n >= 3 && n <= 130)]
#[ensures(|r| r == (n - 3) * 2 + 1)]
fn shifted(n: u8) -> u8 {
    let mut i: u8 = 3;
    let mut j: u8 = 1;
    while i < n { i += 1; j += 2; }
    j
}

#[requires(n <= 240)]
#[ensures(|r| r == n + 15)]
fn equal_strides(n: u8) -> u8 {
    let mut i: u8 = 0;
    let mut j: u8 = 15;
    while i != n { i += 1; j += 1; }
    j
}
"#);
    let report = verify("offsets", &prog, &[]);
    assert_eq!(report.proved.len(), 3, "{:?}", report.results);
    for (name, relation) in [
        ("odd", "i <= 9223372036854775807 && j == i * 2 + 1"),
        ("shifted", "i >= 3 && i <= 130 && j == (i - 3) * 2 + 1"),
        ("equal_strides", "i <= 240 && j == i + 15"),
    ] {
        let r = report.results.iter().find(|r| r.name == name).unwrap();
        let ContractVerdict::Proved { inferred, .. } = &r.verdict else { unreachable!() };
        assert_eq!(inferred.len(), 2, "{inferred:?}");
        assert!(inferred.iter().any(|(_, fact)| fact == relation), "{inferred:?}");
    }
}

#[test]
fn inferred_loop_handles_symbolic_offsets_and_rejects_overflow() {
    let prog = parse_prog(r#"
#[requires(n <= (u64::MAX - bias) / 2)]
#[ensures(|result| result == 2 * n + bias)]
fn double_with_bias(n: u64, bias: u64) -> u64 {
    let mut i: u64 = 0;
    let mut j: u64 = bias;
    while i < n { i += 1; j += 2; }
    j
}

#[requires(start <= n && n - start <= (u64::MAX - bias) / 2)]
#[ensures(|result| result == (n - start) * 2 + bias)]
fn shifted_with_symbolic_start_and_bias(start: u64, n: u64, bias: u64) -> u64 {
    let mut i: u64 = start;
    let mut j: u64 = bias;
    while i < n { i += 1; j += 2; }
    j
}

#[ensures(|result| result == 2 * n + bias)]
fn double_with_bias_unchecked(n: u64, bias: u64) -> u64 {
    let mut i: u64 = 0;
    let mut j: u64 = bias;
    while i < n { i += 1; j += 2; }
    j
}

#[requires(bias >= 254)]
#[ensures(|result| result == 2 + bias)]
fn double_with_bias_overflows(bias: u8) -> u8 {
    let mut i: u8 = 0;
    let mut j: u8 = bias;
    while i < 1 { i += 1; j += 2; }
    j
}
"#);
    let report = verify("symbolic-offsets", &prog, &[]);
    assert!(report.proved.contains("double_with_bias"), "{:?}", report.results);
    assert!(report.proved.contains("shifted_with_symbolic_start_and_bias"), "{:?}", report.results);
    assert!(!report.proved.contains("double_with_bias_unchecked"), "{:?}", report.results);
    let overflows = report.results.iter().find(|r| r.name == "double_with_bias_overflows").unwrap();
    assert!(matches!(overflows.verdict, ContractVerdict::Broken { kind: "overflow", .. }), "{overflows:?}");
}

#[test]
fn inferred_loop_checks_the_stride_origin_and_overflow() {
    let prog = parse_prog(r#"
#[ensures(|ret| ret == 8)]
fn wrong_stride() -> u8 {
    let mut i: u8 = 0;
    let mut j: u8 = 0;
    while i < 4 { i += 1; j += 3; }
    j
}

#[ensures(|ret| ret == 8)]
fn wrong_origin() -> u8 {
    let mut i: u8 = 0;
    let mut j: u8 = 1;
    while i < 4 { i += 1; j += 2; }
    j
}

#[ensures(|ret| ret == 0)]
fn too_far() -> u8 {
    let mut i: u8 = 0;
    let mut j: u8 = 0;
    while i < 2 { i += 1; j += 128; }
    0
}

#[ensures(|ret| ret == 0)]
fn offset_overflow() -> u8 {
    let mut i: u8 = 0;
    let mut j: u8 = 254;
    while i < 1 { i += 1; j += 2; }
    0
}
"#);
    let report = verify("test", &prog, &[]);
    for (name, expected) in [("wrong_stride", "ensures"), ("wrong_origin", "ensures"),
        ("too_far", "overflow"), ("offset_overflow", "overflow")] {
        let r = report.results.iter().find(|r| r.name == name).unwrap();
        assert!(matches!(r.verdict, ContractVerdict::Broken { kind, .. } if kind == expected), "{r:?}");
    }
}

#[test]
fn inferred_loop_never_assumes_preservation_safety_or_progress() {
    let prog = parse_prog(r#"
#[ensures(|ret| ret == 3)]
fn overshoot() -> u8 {
    let mut i: u8 = 0;
    while i < 3 { i += 2; }
    i
}

#[ensures(|ret| ret == n)]
fn stalled(n: u8) -> u8 {
    let mut i: u8 = 0;
    while i < n { i += 0; }
    i
}

#[ensures(|ret| ret == n)]
fn overflow(n: u8) -> u8 {
    let mut i: u8 = 0;
    let mut x: u8 = 255;
    while i < n { i += 1; x += 1; }
    i
}

#[ensures(|ret| ret == 4)]
fn bad_rank() -> u8 {
    let mut i: u8 = 0;
    #[decreases(i)]
    while i < 4 { i += 1; }
    i
}
"#);
    let report = verify("test", &prog, &[]);
    assert!(report.proved.is_empty(), "{:?}", report.results);
    for (name, kind) in [("overshoot", "ensures"), ("bad_rank", "decreases")] {
        let result = report.results.iter().find(|r| r.name == name).unwrap();
        assert!(matches!(result.verdict, ContractVerdict::Broken { kind: k, .. } if k == kind), "{result:?}");
    }
}

#[test]
fn invariant_loops_check_returns_breaks_and_the_zero_iteration_exit() {
    let src = r#"
#[ensures(|r| r == n)]
fn count(n: u64) -> u64 {
    let mut i: u64 = 0;
    #[invariant(i <= n)]
    #[decreases(n - i)]
    loop {
        if i == n { return i; }
        i += 1;
    }
}

#[ensures(|r| r <= n)]
fn stop(n: u64) -> u64 {
    let mut i: u64 = 0;
    #[invariant(i <= n)]
    #[decreases(n - i)]
    while i < n {
        if i == 7 { return i; }
        if i == 5 { break; }
        i += 1;
    }
    i
}

#[ensures(|r| r == n)]
fn bad_return(n: u64) -> u64 {
    let mut i: u64 = 0;
    #[invariant(i <= n)]
    while i < n {
        if i == 1 { return i; }
        i += 1;
    }
    n
}

#[ensures(|r| r == n)]
fn bad_tail(n: u64) -> u64 {
    #[invariant(true)]
    while n > 0 { return n; }
    1
}
"#;
    let report = verify("test", &parse_prog(src), &[]);
    for name in ["count", "stop"] {
        assert!(report.proved.contains(name), "{name}: {:?}", report.results);
    }
    for name in ["bad_return", "bad_tail"] {
        let r = report.results.iter().find(|r| r.name == name).unwrap();
        assert!(matches!(r.verdict, ContractVerdict::Broken { kind: "ensures", .. }), "{r:?}");
    }
}

#[test]
fn broken_loop_invariants_and_decreases_fail_cleanly() {
    let src = r#"
#[requires(n <= 100)]
#[ensures(|ret| ret == n)]
fn bad_entry(n: u64) -> u64 {
    let mut i: u64 = 0;
    #[invariant(i > 0)]
    while i < n {
        i += 1;
    }
    i
}

#[requires(n <= 100)]
#[ensures(|ret| ret == n)]
fn bad_preservation(n: u64) -> u64 {
    let mut i: u64 = 0;
    #[invariant(i == 0)]
    while i < n {
        i += 1;
    }
    i
}

#[requires(n <= 100)]
#[ensures(|ret| ret == n)]
fn bad_decreases(n: u64) -> u64 {
    let mut i: u64 = 0;
    #[invariant(i <= n)]
    #[decreases(i)]
    while i < n {
        i += 1;
    }
    i
}
"#;
    let prog = parse_prog(src);
    let report = verify("test", &prog, &[]);
    assert!(report.proved.is_empty(), "none of the broken loops should prove: {:?}", report.results);
    let entry = report.results.iter().find(|r| r.name == "bad_entry").unwrap();
    assert!(matches!(&entry.verdict, ContractVerdict::Broken { kind: "invariant", reason, .. } if reason.contains("entry")), "unexpected bad_entry verdict: {:?}", entry.verdict);
    let pres = report.results.iter().find(|r| r.name == "bad_preservation").unwrap();
    assert!(matches!(&pres.verdict, ContractVerdict::Broken { kind: "invariant", reason, .. } if reason.contains("not preserved")), "unexpected bad_preservation verdict: {:?}", pres.verdict);
    let dec = report.results.iter().find(|r| r.name == "bad_decreases").unwrap();
    assert!(matches!(&dec.verdict, ContractVerdict::Broken { kind: "decreases", .. }), "unexpected bad_decreases verdict: {:?}", dec.verdict);
}

#[test]
fn loop_invariant_attrs_are_stripped_zero_cost() {
    let src = r#"
#[requires(n <= 1000)]
#[ensures(|ret| ret == n)]
pub fn count_to(n: u64) -> u64 {
    let mut i: u64 = 0;
    #[invariant(i <= n)]
    #[decreases(n - i)]
    while i < n {
        i += 1;
    }
    i
}
"#;
    let prog = parse_prog(src);
    let native_rs = crate::gen::rust_items(&prog, Only::Native);
    let model_rs = crate::gen::rust_items(&prog, Only::Model);
    let fns_rs = crate::gen::functions(&prog).expect("functions");
    for out in [&native_rs, &model_rs, &fns_rs] {
        assert!(!out.contains("invariant"), "loop invariant attr must be stripped:\n{out}");
        assert!(!out.contains("decreases"), "loop decreases attr must be stripped:\n{out}");
        assert!(out.contains("while i < n"), "loop body must remain:\n{out}");
    }
    let stripped = strip_contract_attrs(src).expect("should strip raw .rs");
    assert!(!stripped.contains("invariant"));
    assert!(!stripped.contains("decreases"));
    assert_eq!(stripped.lines().count(), src.lines().count(), "line numbers must be preserved");
}

#[test]
fn overflowing_methods_prove_low_and_flag_and_refute_false_claims() {
    let mut src = String::new();
    for ty in ["u8", "i8", "u16", "i16", "u32", "i32", "u64", "i64"] {
        let unsigned = ty.starts_with('u');
        for (op, wrap) in [("add", "wrapping_add"), ("sub", "wrapping_sub"), ("mul", "wrapping_mul")] {
            let flag_expr = match (op, unsigned) {
                ("add", true) => "r.0 < a",
                ("add", false) => "(a > 0 && b > 0 && r.0 < 0) || (a < 0 && b < 0 && r.0 >= 0)",
                ("sub", true) => "a < b",
                ("sub", false) => "(a >= 0 && b < 0 && r.0 < 0) || (a < 0 && b >= 0 && r.0 >= 0)",
                ("mul", true) => "b != 0 && r.0 / b != a",
                ("mul", false) => "",
                _ => unreachable!(),
            };
            if op == "mul" && !unsigned {
                src.push_str(&format!(
                    "#[ensures(|r| r.0 == a.{wrap}(b))]\n\
                     #[ensures(|r| !r.1 || b != 0)]\n\
                     #[ensures(|r| !(a == {ty}::MIN && b == -1) || (r.1 && r.0 == {ty}::MIN))]\n\
                     #[ensures(|r| !(b == 2 && a == {ty}::MAX) || r.1)]\n\
                     #[ensures(|r| !(b == -2 && a == {ty}::MIN) || r.1)]\n\
                     fn ov_{ty}_{op}(a: {ty}, b: {ty}) -> ({ty}, bool) {{ a.overflowing_{op}(b) }}\n"
                ));
            } else {
                src.push_str(&format!(
                    "#[ensures(|r| r.0 == a.{wrap}(b))]\n\
                     #[ensures(|r| r.1 == ({flag_expr}))]\n\
                     fn ov_{ty}_{op}(a: {ty}, b: {ty}) -> ({ty}, bool) {{ a.overflowing_{op}(b) }}\n"
                ));
            }
        }
    }
    src.push_str(
        "#[ensures(|r| r.0 == a.wrapping_add(b) && r.1 == (r.0 < a))]\n\
         fn ov_destruct(a: u64, b: u64) -> (u64, bool) { let (v, ov) = a.overflowing_add(b); (v, ov) }\n\
         #[ensures(|r| r.1 == (a == i64::MIN && b == -1))]\n\
         fn ov_i64_mul_bad_flag(a: i64, b: i64) -> (i64, bool) { a.overflowing_mul(b) }\n\
         #[ensures(|r| r.0 == a.wrapping_add(1))]\n\
         fn ov_u8_add_bad_low(a: u8, b: u8) -> (u8, bool) { a.overflowing_add(b) }\n\
         #[ensures(|r| !r.1)]\n\
         fn ov_i64_mul_const_bad(a: i64) -> (i64, bool) { a.overflowing_mul(-2) }\n",
    );
    let prog = parse_prog(&src);
    let report = verify("test", &prog, &[]);
    for ty in ["u8", "i8", "u16", "i16", "u32", "i32", "u64", "i64"] {
        for op in ["add", "sub", "mul"] {
            let name = format!("ov_{ty}_{op}");
            assert!(report.proved.contains(&name), "{name} should prove: {:?}", report.results.iter().find(|r| r.name == name));
        }
    }
    assert!(report.proved.contains("ov_destruct"), "ov_destruct should prove: {:?}", report.results);
    for bad in ["ov_i64_mul_bad_flag", "ov_u8_add_bad_low", "ov_i64_mul_const_bad"] {
        let entry = report.results.iter().find(|r| r.name == bad).unwrap();
        assert!(matches!(&entry.verdict, ContractVerdict::Broken { kind: "ensures", counterexample, .. } if !counterexample.is_empty()), "{bad}: {:?}", entry.verdict);
    }
    let facts = crate::formal::control::elide::emit_proof_facts(&prog, &report);
    assert!(facts.contains("no_overflow ov_u64_add") && facts.contains("unreachable_trap ov_u64_add"), "{facts}");
    assert!(facts.contains("no_overflow ov_i64_mul") && facts.contains("unreachable_trap ov_i64_mul"), "{facts}");
}

#[test]
fn checked_and_saturating_mul_contracts_prove_and_refute() {
    let src = r#"
#[ensures(|r| r.is_some() == (a <= u8::MAX - b))]
fn chk_u8_add(a: u8, b: u8) -> Option<u8> { a.checked_add(b) }

#[ensures(|r| r.is_none() == (a < b))]
fn chk_u64_sub(a: u64, b: u64) -> Option<u64> { a.checked_sub(b) }

#[ensures(|r| !(a == i64::MIN && b == -1) || r.is_none())]
#[ensures(|r| !(a == i64::MAX && b == 2) || r.is_none())]
#[ensures(|r| !(a == 10 && b == 20) || (r.is_some() && r.unwrap() == 200))]
fn chk_i64_mul(a: i64, b: i64) -> Option<i64> { a.checked_mul(b) }

#[ensures(|r| r.is_some())]
fn chk_u8_add_bad(a: u8, b: u8) -> Option<u8> { a.checked_add(b) }

#[ensures(|r| r >= a || b == 0)]
fn sat_u64_mul(a: u64, b: u64) -> u64 { a.saturating_mul(b) }

#[ensures(|r| !(a == i64::MIN && b == -1) || r == i64::MAX)]
#[ensures(|r| !(a == i64::MIN && b == 2) || r == i64::MIN)]
fn sat_i64_mul(a: i64, b: i64) -> i64 { a.saturating_mul(b) }

#[ensures(|r| r < i64::MAX)]
fn sat_i64_mul_bad(a: i64, b: i64) -> i64 { a.saturating_mul(b) }
"#;
    let prog = parse_prog(src);
    let report = verify("test", &prog, &[]);
    for ok in ["chk_u8_add", "chk_u64_sub", "chk_i64_mul", "sat_u64_mul", "sat_i64_mul"] {
        assert!(report.proved.contains(ok), "{ok} should prove: {:?}", report.results.iter().find(|r| r.name == ok));
    }
    for bad in ["chk_u8_add_bad", "sat_i64_mul_bad"] {
        let entry = report.results.iter().find(|r| r.name == bad).unwrap();
        assert!(matches!(&entry.verdict, ContractVerdict::Broken { kind: "ensures", .. }), "{bad}: {:?}", entry.verdict);
    }
}

#[test]
fn inherent_impl_methods_verify_audit_and_invalidate_callers() {
    let src = r#"
pub struct Counter {
    pub value: u8,
}

impl Counter {
    #[ensures(|r| r.value == v)]
    pub fn new(v: u8) -> Self {
        Counter { value: v }
    }

    #[requires(self.value < 100)]
    #[ensures(|r| self.value == old(self.value) + 1 && r == self.value)]
    pub fn bump(&mut self) -> u8 {
        self.value += 1;
        self.value
    }

    #[requires(self.value < 99)]
    #[ensures(|r| self.value == old(self.value) + 2 && r == self.value)]
    pub fn bump_twice(&mut self) -> u8 {
        self.bump();
        self.bump()
    }

    #[requires(y < 10)]
    #[ensures(|r| r == self.value)]
    pub fn read(&self, y: u8) -> u8 {
        self.value
    }
}

#[requires(v < 99)]
#[ensures(|r| r == v + 2)]
pub fn run(v: u8) -> u8 {
    let mut c = Counter::new(v);
    c.bump_twice();
    c.read(0)
}
"#;
    let prog = parse_prog(src);
    let report = verify("inherent", &prog, &[]);
    for ok in ["Counter::new", "Counter::bump", "Counter::bump_twice", "Counter::read", "run"] {
        assert!(report.proved.contains(ok), "{ok}: {:?}", report.results);
    }
    let audited = audit(&prog, &[]);
    assert!(
        audited.iter().any(|a| a.fn_name == "Counter::read" && a.status == ContractAuditStatus::Redundant && a.expr.contains("y < 10")),
        "{audited:?}"
    );
    let broken = src.replace("#[requires(self.value < 100)]", "#[requires(self.value < 50)]");
    let report = verify("inherent", &parse_prog(&broken), &[]);
    let entry = report.results.iter().find(|r| r.name == "Counter::bump_twice").unwrap();
    assert!(matches!(entry.verdict, ContractVerdict::Broken { kind: "precondition", .. }), "{entry:?}");
}
