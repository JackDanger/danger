//! Parameterized / unbounded inductive invariant proving wired directly to
//! `danger_rt::engines::smt_induction::prove_inductive` (Z3 SMT-LIB2 `QF_LIA`).

use std::collections::HashSet;

use danger_rt::engines::smt_induction::{prove_inductive, SmtResult};

use crate::ast::{FetchOp, Op, Program, Rhs, Stmt, StmtKind};
use crate::formal::Finding;
use crate::lexer::render;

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

    for inv in &program.invariants {
        let expr = render(&inv.expr);
        let target_opt = monotonic.iter().find(|v| expr.contains(v.as_str()));

        if use_smt {
            if let Some(target) = target_opt {
                if let Some(init_val) = program
                    .shared
                    .iter()
                    .find(|s| s.name == ***target)
                    .and_then(|s| render(&s.init).trim().parse::<i64>().ok())
                {
                    let decl = "(declare-const v Int) (declare-const v_next Int)";
                    let init = format!("(= v {init_val})");
                    let trans = "(> v_next v)";
                    let (inv_cur, inv_next) = if let Some((op_str, smt_op)) = [
                        ("==", "="),
                        ("<=", "<="),
                        (">=", ">="),
                        ("<", "<"),
                        (">", ">"),
                    ]
                    .into_iter()
                    .find(|(tok, _)| expr.contains(tok))
                    {
                        let rhs = expr
                            .split(op_str)
                            .nth(1)
                            .and_then(|s| s.trim().split_whitespace().next())
                            .and_then(|s| s.parse::<i64>().ok());
                        let Some(rhs) = rhs else {
                            findings.push(Finding::info(
                                module,
                                "unbounded",
                                None,
                                format!("invariant `{}` could not be lowered to QF_LIA", inv.name),
                            ));
                            continue;
                        };
                        (format!("({smt_op} v {rhs})"), format!("({smt_op} v_next {rhs})"))
                    } else {
                        findings.push(Finding::info(
                            module,
                            "unbounded",
                            None,
                            format!("invariant `{}` could not be lowered to QF_LIA", inv.name),
                        ));
                        continue;
                    };

                    match prove_inductive("QF_LIA", decl, &init, trans, &inv_cur, &inv_next) {
                        SmtResult::Proved => {
                            findings.push(Finding::pass(
                                module,
                                "unbounded",
                                None,
                                format!("invariant `{}` proved inductive for all N (z3)", inv.name),
                            ));
                            continue;
                        }
                        SmtResult::Counterexample(cti) => {
                            findings.push(Finding::error(
                                module,
                                "unbounded",
                                None,
                                format!(
                                    "invariant `{}` failed induction (z3): {}",
                                    inv.name,
                                    cti.lines().next().unwrap_or("CTI")
                                ),
                            ));
                            continue;
                        }
                        SmtResult::Unavailable => {}
                    }
                }
            }
        }

        if expr.contains("forall") || target_opt.is_some() {
            findings.push(Finding::info(
                module,
                "unbounded",
                None,
                format!(
                    "invariant `{}` touches monotonic/quantified state — pass `--prove` for Z3 induction",
                    inv.name
                ),
            ));
        }
    }

    findings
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
