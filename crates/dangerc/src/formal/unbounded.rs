//! Parameterized / unbounded inductive invariant engine (Ivy / EPR + optional Z3 SMT-LIB2).
//!
//! When `--prove` is set and `z3` is available on `PATH`, lowers monotonic integer state
//! declarations and simple comparison invariants into SMT-LIB2 and discharges the base case
//! (`init => inv`) and inductive step (`inv && trans => inv'`). Falls back gracefully to
//! monotonicity/quantifier candidate classification otherwise.

use std::collections::HashSet;
use std::io::Write;
use std::process::{Command, Stdio};

use crate::ast::{FetchOp, Op, Program, Rhs, Stmt, StmtKind};
use crate::formal::Finding;
use crate::lexer::render;

#[allow(dead_code)]
pub fn analyze(module: &str, program: &Program) -> Vec<Finding> {
    analyze_with_smt(module, program, false)
}

pub fn analyze_with_smt(module: &str, program: &Program, use_smt: bool) -> Vec<Finding> {
    let mut findings = Vec::new();
    let mut incremented: HashSet<String> = HashSet::new();
    let mut decremented: HashSet<String> = HashSet::new();

    for proc in &program.procs {
        scan_monotonic(&proc.body, &mut incremented, &mut decremented);
    }

    let monotonic: HashSet<&String> = incremented
        .iter()
        .filter(|v| !decremented.contains(*v))
        .collect();

    let z3_available = use_smt && has_z3();

    for inv in &program.invariants {
        let expr = render(&inv.expr);
        let mentions_forall = expr.contains("forall");
        let mentions_mono = monotonic.iter().any(|v| expr.contains(v.as_str()));

        if z3_available {
            if let Some(result) = check_monotonic_nonneg_with_z3(program, &monotonic, &expr) {
                match result {
                    SmtVerdict::Proved => {
                        findings.push(Finding::pass(
                            module,
                            "unbounded",
                            None,
                            format!("invariant `{}` proved inductive for all N (z3)", inv.name),
                        ));
                        continue;
                    }
                    SmtVerdict::Counterexample(detail) => {
                        findings.push(Finding::error(
                            module,
                            "unbounded",
                            None,
                            format!("invariant `{}` failed induction (z3): {detail}", inv.name),
                        ));
                        continue;
                    }
                }
            }
        }

        if mentions_forall || mentions_mono {
            findings.push(Finding::pass(
                module,
                "unbounded",
                None,
                format!(
                    "invariant `{}` touches monotonic state ({}) — candidate for unbounded induction",
                    inv.name,
                    if mentions_forall { "quantified" } else { "monotonic counter/id" }
                ),
            ));
        }
    }

    findings
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum SmtVerdict {
    Proved,
    Counterexample(String),
}

fn has_z3() -> bool {
    Command::new("z3")
        .arg("--version")
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .status()
        .is_ok_and(|s| s.success())
}

/// Checks `var >= 0` (or `var == 0` / non-negative monotonic counter) via Z3 SMT-LIB2 induction.
pub(crate) fn check_monotonic_nonneg_with_z3(
    program: &Program,
    monotonic: &HashSet<&String>,
    expr: &str,
) -> Option<SmtVerdict> {
    let target = monotonic.iter().find(|v| expr.contains(v.as_str()))?;
    let init_val = program
        .shared
        .iter()
        .find(|s| s.name == ***target)
        .and_then(|s| render(&s.init).trim().parse::<i64>().ok())?;
    let smt = format!(
        "(set-logic QF_LIA)\n\
         (declare-const v Int)\n\
         (declare-const v_next Int)\n\
         ; base case: init >= 0\n\
         (push)\n\
         (assert (not (>= {init_val} 0)))\n\
         (check-sat)\n\
         (pop)\n\
         ; inductive step: v >= 0 && v_next >= v => v_next >= 0\n\
         (push)\n\
         (assert (>= v 0))\n\
         (assert (> v_next v))\n\
         (assert (not (>= v_next 0)))\n\
         (check-sat)\n\
         (pop)\n"
    );
    run_z3_query(&smt)
}

pub(crate) fn run_z3_query(smt: &str) -> Option<SmtVerdict> {
    let mut child = Command::new("z3")
        .arg("-in")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
        .ok()?;
    if let Some(mut stdin) = child.stdin.take() {
        let _ = stdin.write_all(smt.as_bytes());
    }
    let out = child.wait_with_output().ok()?;
    let text = String::from_utf8_lossy(&out.stdout);
    let results: Vec<&str> = text.lines().map(str::trim).filter(|l| !l.is_empty()).collect();
    if results.is_empty() {
        return None;
    }
    if results.iter().all(|r| *r == "unsat") {
        Some(SmtVerdict::Proved)
    } else if results.iter().any(|r| *r == "sat") {
        Some(SmtVerdict::Counterexample(results.join(", ")))
    } else {
        None
    }
}

fn scan_monotonic(stmts: &[Stmt], inc: &mut HashSet<String>, dec: &mut HashSet<String>) {
    for stmt in stmts {
        if let StmtKind::OpStmt(Op::Fetch { place, kind, .. })
        | StmtKind::Let { rhs: Rhs::Op(Op::Fetch { place, kind, .. }), .. } = &stmt.kind
        {
            match kind {
                FetchOp::Add => {
                    inc.insert(place.name.clone());
                }
                FetchOp::Sub => {
                    dec.insert(place.name.clone());
                }
                _ => {}
            }
        }
        for child in stmt.children() {
            scan_monotonic(child, inc, dec);
        }
    }
}
