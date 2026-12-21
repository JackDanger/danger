//! Parameterized / unbounded inductive invariant checking over monotonic state.

use std::collections::HashSet;

use crate::ast::{FetchOp, Op, Program, Stmt, StmtKind};
use crate::formal::{Finding, Severity};
use crate::lexer::render;

pub fn analyze(module: &str, program: &Program) -> Vec<Finding> {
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
        let mentions_forall = expr.contains("forall");
        let mentions_mono = monotonic.iter().any(|v| expr.contains(v.as_str()));
        if mentions_forall || mentions_mono {
            findings.push(Finding {
                module: module.to_owned(),
                analysis: "unbounded",
                severity: Severity::Pass,
                line: None,
                message: format!(
                    "invariant `{}` touches monotonic state ({}) — candidate for unbounded induction",
                    inv.name,
                    if mentions_forall { "quantified" } else { "monotonic counter/id" }
                ),
            });
        }
    }

    findings
}

fn scan_monotonic(stmts: &[Stmt], inc: &mut HashSet<String>, dec: &mut HashSet<String>) {
    for stmt in stmts {
        if let StmtKind::OpStmt(Op::Fetch { place, kind, .. })
        | StmtKind::Let { rhs: crate::ast::Rhs::Op(Op::Fetch { place, kind, .. }), .. } = &stmt.kind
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
