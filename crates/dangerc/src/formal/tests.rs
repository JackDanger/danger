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
    assert!(report.findings.iter().any(|f| f.analysis == "weak-mem" && f.severity == Severity::Warning));
    assert!(report.orderings.iter().any(|s| s.var == "ready" && s.weakest_sound == "release"));
}

#[test]
fn synthesizes_relaxed_for_hint_and_lock_orderings_for_indexed_proc() {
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
    assert!(report.orderings.iter().any(|s| s.var == "locked" && s.op == "rmw" && s.weakest_sound == "acquire"));
    assert!(report.orderings.iter().any(|s| s.var == "second_chance" && s.weakest_sound == "relaxed"));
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
        recovery {
            let _ = primary_bit;
        }
    "#;
    let prog = parse_dg(src);
    let report = analyze_program("hdr", Path::new("hdr.dg"), &prog, MemoryModel::Rc11, false);
    assert!(report.findings.iter().any(|f| f.analysis == "durability" && f.message.contains("flip-before-flush")));
    assert!(report.findings.iter().any(|f| f.analysis == "durability" && f.message.contains("1/2 durable var(s)")));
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
    assert!(comp.iter().any(|f| f.severity == Severity::Pass && f.message.contains("1 cross-module")));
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
    assert!(tso.orderings.iter().any(|s| s.var == "ready" && s.weakest_sound == "relaxed"));
    assert!(arm.orderings.iter().any(|s| s.var == "ready" && s.weakest_sound == "release"));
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
    assert!(report.findings.iter().any(|f| f.analysis == "dpor-mover" && f.severity == Severity::Pass));
    assert!(report.findings.iter().any(|f| f.analysis == "const-time" && f.severity == Severity::Warning));
}

#[test]
fn checks_mpst_orphan_and_cycle_detection() {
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
    assert!(report.findings.iter().any(|f| f.analysis == "mpst" && f.message.contains("cyclic")));
}

#[test]
fn z3_proves_monotonic_counter_inductive_for_all_n() {
    let src = r#"
        shared seq: u64 = 0;
        proc worker[i in 0..2] {
            fetch seq += 1;
        }
        invariant seq_nonneg: seq >= 0;
    "#;
    let prog = parse_dg(src);
    let report = super::analyze_program_with_options("mono", Path::new("mono.dg"), &prog, MemoryModel::Rc11, false, true);
    let found = report.findings.iter().find(|f| f.analysis == "unbounded").expect("expected unbounded finding");
    assert_eq!(found.severity, Severity::Pass);
    assert!(
        found.message.contains("proved inductive for all N (z3)") || found.message.contains("monotonic"),
        "unexpected message: {}",
        found.message
    );
}
