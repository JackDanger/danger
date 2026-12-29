use std::path::Path;

use super::{analyze_program, contracts, MemoryModel, Severity};
use crate::{lexer, parser};

fn parse_dg(src: &str) -> crate::ast::Program {
    let tokens = lexer::lex(src).expect("lex failed");
    parser::parse(tokens).expect("parse failed")
}

#[test]
fn detects_relaxed_mp_hazard_on_arm64() {
    let src = r#"
        shared data: u64 = 0;
        shared ready: bool = false;
        proc writer {
            store @relaxed data = 42;
            store @relaxed ready = true;
        }
        proc reader {
            let r: bool = load @relaxed ready;
            let d: u64 = load @relaxed data;
        }
    "#;
    let prog = parse_dg(src);
    let report = analyze_program("mp", Path::new("mp.dg"), &prog, MemoryModel::Arm64, true);
    assert!(report
        .findings
        .iter()
        .any(|f| f.analysis == "weak-mem" && f.severity == Severity::Error && f.message.contains("exec-graph MP violation")));
}

#[test]
fn never_synthesizes_orderings_from_flattened_loops_or_indexed_workers() {
    let src = r#"
        shared locked: bool = false;
        shared second_chance: bool = false;
        proc worker[i in 0..2] {
            loop {
                let prev: bool = swap locked = true;
                if !prev { break; }
            }
            store second_chance = true;
            store locked = false;
        }
    "#;
    let prog = parse_dg(src);
    let report = analyze_program("spin", Path::new("spin.dg"), &prog, MemoryModel::Arm64, true);
    assert!(report.findings.iter().any(|f| f.analysis == "weak-mem" && f.severity == Severity::Info));
    assert!(report.orderings.is_empty());
}

#[test]
fn checks_durability_and_recovery_coverage() {
    let src = r#"
        #[durable]
        shared primary_bit: bool = false;
        #[durable]
        shared header_data: u64 = 0;
        proc writer {
            store header_data = 1;
            store primary_bit = true;
        }
        invariant consistent: !primary_bit || header_data == 1;
        recovery {}
    "#;
    let prog = parse_dg(src);
    let report = analyze_program("hdr", Path::new("hdr.dg"), &prog, MemoryModel::Rc11, false);
    assert!(report
        .findings
        .iter()
        .any(|f| f.analysis == "durability" && f.severity == Severity::Error && f.message.contains("crash-safety violation")));
}

#[test]
fn checks_stratified_invariants_and_rely_guarantee_composition() {
    let a = parse_dg(r#"
        shared x: u64 = 0;
        guarantees pinned_txn: true;
        local invariant local_ok: true;
    "#);
    let b = parse_dg(r#"
        shared y: u64 = 0;
        requires pinned_txn: true;
        requires missing_obl: true;
        assumed invariant assumed_ok: true;
    "#);
    let rep_a = analyze_program("a", Path::new("a.dg"), &a, MemoryModel::Rc11, false);
    let rep_b = analyze_program("b", Path::new("b.dg"), &b, MemoryModel::Rc11, false);
    assert!(rep_a.findings.iter().any(|f| f.analysis == "stratify" && f.message.contains("1 local")));
    assert!(rep_b.findings.iter().any(|f| f.analysis == "stratify" && f.message.contains("1 assumed")));
    let comp = contracts::analyze_composition(&[("a".into(), a), ("b".into(), b)]);
    assert!(comp.iter().any(|f| f.severity == Severity::Info && f.message.contains("1 cross-module")));
    assert!(comp.iter().any(|f| f.severity == Severity::Warning && f.message.contains("missing_obl")));
}

#[test]
fn detects_drift_in_rust_binding() {
    let prog = parse_dg(r#"
        binds "nonexistent/file.rs::MissingFn";
        shared x: u64 = 0;
    "#);
    let report = analyze_program("bind", Path::new("bind.dg"), &prog, MemoryModel::Rc11, false);
    assert!(report.findings.iter().any(|f| f.analysis == "binds" && f.severity == Severity::Error));
}

#[test]
fn detects_state_packing_opportunity() {
    let prog = parse_dg(r#"
        shared flag_a: bool = false;
        shared flag_b: bool = false;
        shared lock_bit: bool = false;
    "#);
    let report = analyze_program("pack", Path::new("pack.dg"), &prog, MemoryModel::Rc11, false);
    assert!(report.findings.iter().any(|f| f.analysis == "state-pack" && f.message.contains("AtomicU8")));

    let mixed = parse_dg(r#"
        shared flag_a: bool = false;
        shared small_id: u8 = 0;
    "#);
    let report = analyze_program("pack_mixed", Path::new("pack_mixed.dg"), &mixed, MemoryModel::Rc11, false);
    assert!(report
        .findings
        .iter()
        .any(|f| f.analysis == "state-pack" && f.message.contains("AtomicU16") && f.message.contains("9 bits")));
}

#[test]
fn binding_check_respects_identifier_boundaries() {
    assert!(super::bind::contains_item_decl("pub fn commit_inner() {}", "commit_inner"));
    assert!(!super::bind::contains_item_decl("pub fn commit_inner() {}", "commit"));
    assert!(!super::bind::contains_item_decl("fn not_commit() {}", "commit"));
    assert!(super::bind::contains_item_decl("struct Foo {\n}", "Foo"));
    assert!(!super::bind::contains_item_decl("// fn commented()", "commented"));
    assert!(!super::bind::contains_item_decl(r#"const S: &str = "fn quoted()";"#, "quoted"));
    assert!(super::bind::contains_item_decl("pub fn\n   multiline() {}", "multiline"));
}

#[test]
fn x86_tso_allows_relaxed_store_store_where_arm64_needs_release() {
    let src = r#"
        shared data: u64 = 0;
        shared ready: bool = false;
        proc writer {
            store @relaxed data = 42;
            store @relaxed ready = true;
        }
        proc reader {
            let r: bool = load @relaxed ready;
            let d: u64 = load @relaxed data;
        }
    "#;
    let prog = parse_dg(src);
    let tso = analyze_program("mp", Path::new("mp.dg"), &prog, MemoryModel::X86Tso, true);
    let arm = analyze_program("mp", Path::new("mp.dg"), &prog, MemoryModel::Arm64, true);
    assert!(tso.findings.iter().any(|f| f.analysis == "weak-mem" && f.severity == Severity::Pass));
    assert!(arm.findings.iter().any(|f| f.analysis == "weak-mem" && f.severity == Severity::Error));
}

#[test]
fn checks_csl_dpor_and_secret_branching() {
    let src = r#"
        shared secret_key: u64 = 0;
        shared m: Mutex<u64> = 0;
        proc worker[i in 0..2] {
            let k: u64 = load secret_key;
            if secret_key > 0 {
                lock g = m {
                    *g += 1;
                }
            }
        }
    "#;
    let prog = parse_dg(src);
    let report = analyze_program("sec", Path::new("sec.dg"), &prog, MemoryModel::Arm64, false);
    assert!(report.findings.iter().any(|f| f.analysis == "csl" && f.severity == Severity::Pass));
    assert!(report.findings.iter().any(|f| f.analysis == "dpor-mover" && f.severity == Severity::Info));
    assert!(report.findings.iter().any(|f| f.analysis == "const-time" && f.severity == Severity::Warning));
}

#[test]
fn compares_both_endpoints_and_flags_the_extra_send() {
    let src = r#"
        enum Msg { Ping(u64), Pong(u64), Orphan(u64) }
        proc a {
            send to b: Msg::Ping(1);
            receive {
                Msg::Pong(x) => {}
            }
        }
        proc b {
            receive {
                Msg::Ping(x) => {}
            }
            send to a: Msg::Pong(2);
            send to a: Msg::Orphan(3);
        }
    "#;
    let prog = parse_dg(src);
    let report = analyze_program("mpst", Path::new("mpst.dg"), &prog, MemoryModel::Rc11, false);
    assert!(report.findings.iter().any(|f| f.analysis == "mpst" && f.message.contains("Orphan")));
    assert!(report.findings.iter().any(|f| f.analysis == "mpst" && f.severity == Severity::Warning));
}

#[test]
fn induction_is_opt_in_and_must_prove_the_requested_predicate() {
    let prog = parse_dg("
        shared seq: u64 = 0;
        proc worker[i in 0..2] { fetch seq += 1; }
        invariant stays_zero: seq == 0;
    ");
    for prove in [false, true] {
        let checks = std::sync::Mutex::new(super::antt::Checks::default());
        let report = super::analyze_program_with_options_sync(
            "counter",
            Path::new("counter.dg"),
            &prog,
            super::SyncOptions {
                model: MemoryModel::Rc11,
                synthesize: false,
                proof: prove.then_some(&checks),
                progress: None,
                spec: false,
            },
        );
        let found = report.findings.iter().find(|f| f.analysis == "unbounded").unwrap();
        assert_eq!(found.severity, if prove { Severity::Error } else { Severity::Info });
        assert!(found.message.contains("stays_zero"));
    }
}

/// AnTT checks some proofs of Z3 a second time. One that it cannot read is still a proof.
#[test]
fn a_claim_that_antt_cannot_read_stays_proved() {
    if !super::live_z3() {
        return;
    }
    let judged = |claim: &str| {
        let program = parse_dg(&format!("shared x: u8 = 2; shared y: u8 = 0; proc p {{ store x = 1; }} proc q {{ store y = 3; }} invariant claim: {claim};"));
        let checks = std::sync::Mutex::new(super::antt::Checks::default());
        let report = super::analyze_program_with_options_sync(
            "pair",
            Path::new("pair.dg"),
            &program,
            super::SyncOptions {
                model: MemoryModel::Rc11,
                synthesize: false,
                proof: Some(&checks),
                progress: None,
                spec: false,
            },
        );
        let gaps: Vec<Severity> = report.findings.iter().filter(|f| f.message.starts_with("AnTT lowering unsupported")).map(|f| f.severity).collect();
        (report.findings.iter().any(|f| f.severity == Severity::Error), gaps)
    };
    assert_eq!(judged("!(y <= 0 && x < 0)"), (false, vec![Severity::Info]));
    assert_eq!(judged("!(y <= 0 && x < 2)"), (true, vec![Severity::Error]));
}

#[test]
fn network_analysis_reports_the_mailbox_instead_of_simulating_a_sample_node() {
    for name in ["value", "dedup_seen"] {
        let program = parse_dg(&format!("enum Msg {{ Ping }}
            proc a {{ let {name}: u64 = 0; send to b: Msg::Ping; }}
            proc b mailbox<Msg>(lossy, duplicating) {{ receive {{ Msg::Ping => {{}} }} }}"));
        let findings = super::distributed::analyze("mail", &program);
        assert_eq!(findings.len(), 1);
        assert_eq!(findings[0].severity, Severity::Info);
        assert!(findings[0].message.contains("0..=2 copies"));
    }
}

#[test]
fn weak_memory_uses_initial_values_and_exact_store_order() {
    let source = "shared x: u8 = 3;
                  shared y: u8 = 4;
                  proc a { store @relaxed x = 8; let r = load @relaxed y; }
                  proc b { store @relaxed y = 7; let s = load @relaxed x; }";
    let check = |text: &str| {
        let (findings, _) = super::weak_mem::analyze("sb", &parse_dg(text), MemoryModel::Arm64, true);
        findings.into_iter().next().unwrap()
    };
    let sb = check(source);
    assert_eq!(sb.severity, Severity::Error);
    assert!(sb.message.contains("Some(4)") && sb.message.contains("Some(3)"));
    for unsupported in [
        source.replace("x = 8", "x = 2 + 6"),
        source.replace("x = 8", "x = 3"),
        source.replace("store @relaxed x = 8; let r = load @relaxed y;", "let r = load @relaxed y; store @relaxed x = 8;"),
    ] {
        assert_eq!(check(&unsupported).severity, Severity::Info);
    }
}

#[test]
fn malformed_or_assumed_translation_contracts_are_never_discharged() {
    for src in [
        "guarantees tv_shift: x * 0 == x << 64;",
        "guarantees tv_nested: x + 0 == x << 0 || false;",
        "requires tv_assumed: x * 8 == x << 3;",
        "guarantees tv_width: x * 8u8 == x << 3;",
    ] {
        let program = parse_dg(src);
        let mut findings = Vec::new();
        let remaining = super::translation_val::discharge("tv", &program, &mut findings);
        assert_eq!(remaining.contracts.len(), 1);
        assert_eq!(findings[0].severity, Severity::Error);
    }
}

#[test]
fn durability_checks_real_predicates_before_flush_and_beyond_eight_writes() {
    let template = format!("
        #[durable] shared payload: u64 = 0;
        #[durable] shared published: u64 = 0;
        proc writer {{ {}
            store published = 1;
            persist_barrier();
        }}
        invariant ok: published == 0 || payload == 1;",
        "store payload = 1;".repeat(8));
    let check = |src: &str| super::durability::analyze("dur", &parse_dg(src))[0].severity;
    assert_eq!(check(&template), Severity::Error);
    assert_eq!(check(&template.replace("store published", "persist_barrier(); store published")), Severity::Pass);
    assert_eq!(check(&format!("{template} recovery {{ store payload = 1; }}")), Severity::Pass);
    assert_eq!(check(&format!("{template} recovery {{ repair(); }}")), Severity::Info);
    assert_eq!(check(&template.replace("store published = 1", "store published = make_flag()")), Severity::Info);
    assert_eq!(check(&template.replace("persist_barrier()", "do_not_persist()")), Severity::Info);
    assert_eq!(check(template.split("invariant").next().unwrap()), Severity::Info);
}

#[test]
fn timing_reports_neither_invented_probabilities_nor_leaks_from_constant_comparisons() {
    let looped = parse_dg("shared seq: u8 = 0; proc worker { loop { fetch seq += 1; } }");
    assert!(super::prob_timing::analyze("loop", &looped).is_empty());
    for (cmp, sensitive) in [("> 0", true), ("> 255", false), ("== 19", true), (">= 0", false)] {
        let program = parse_dg(&format!("shared secret: u8 = 0;
            proc worker {{ let s = load secret; if s {cmp} {{ let a: u64 = 0; }} }}"));
        let findings = super::prob_timing::analyze("branch", &program);
        assert_eq!(findings.iter().any(|f| f.analysis == "const-time"), sensitive);
        assert!(findings.iter().all(|f| f.analysis != "spectre-v1" && f.severity != Severity::Pass));
    }
}

#[test]
fn session_labels_require_a_matching_real_receive_in_the_same_position() {
    let source = "enum Msg { Ping, Pong }
        proc a { send to b: Msg::Ping; receive { Msg::Pong => {} } }
        proc b { receive { Msg::Ping => {} } send to a: Msg::Pong; }";
    let checked = |text: &str| super::session::analyze("pair", &parse_dg(text))[0].severity;
    assert_eq!(checked(source), Severity::Pass);
    assert_eq!(checked(&source.replace("Msg::Pong =>", "Msg::Ping =>")), Severity::Warning);
    assert_eq!(checked(&source.replace("Msg::Pong =>", "_ =>")), Severity::Info);
}

#[test]
fn names_alone_and_self_guarantees_cannot_discharge_a_contract() {
    let client = parse_dg("requires ready: true; guarantees ready: true;");
    let provider = parse_dg("guarantees ready: false;");
    let findings = contracts::analyze_composition(&[("a".into(), client), ("b".into(), provider)]);
    assert_eq!(findings.len(), 1);
    assert_eq!(findings[0].severity, Severity::Warning);
}
#[test]
fn lemma_items_bind_names_the_induction_can_order() {
    let prog = parse_dg(
        "shared y: u8 = 0;
         lemma y_even: (y & 1) == 0;
         lemma y_small: y <= 252;
         invariant y_bounded: y <= 254;",
    );
    let names: Vec<&str> = prog.lemmas.iter().map(|l| l.name.as_str()).collect();
    assert_eq!(names, ["y_even", "y_small"]);


    // The target invariant stays in its own list: the chain assumes lemmas,
    // it does not swallow them into the target's obligations.
    assert_eq!(prog.invariants.len(), 1);
    assert_eq!(prog.invariants[0].name, "y_bounded");
}

#[test]
fn an_lemma_order_use_is_recipe_for_the_target() {
    // The chain reads the model rather than reordering: an empty lemma list
    // means the induction treats invariants exactly as today.
    let plain = parse_dg("shared y: u8 = 0; invariant y_bounded: y <= 254;");
    assert!(plain.lemmas.is_empty());
}
