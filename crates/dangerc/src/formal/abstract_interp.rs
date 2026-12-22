//! Cousot-style interval abstract interpretation wired directly to
//! `danger_rt::engines::abstract_interp::{Interval, fixpoint_with_widening}`.

use danger_rt::engines::abstract_interp::{fixpoint_with_widening, Interval};

use super::scalar;
use crate::ast::{FetchOp, Op, Program, Rhs, SharedKind, Stmt, StmtKind};
use crate::formal::Finding;

pub fn analyze(module: &str, program: &Program) -> Vec<Finding> {
    let mut findings = Vec::new();
    for shared in &program.shared {
        let SharedKind::Atomic { prim } = &shared.kind else {
            continue;
        };
        if shared.havoc || prim == "bool" {
            continue;
        }
        let Some(init_val) = scalar::literal(prim, &shared.init) else {
            continue;
        };
        let mut max_delta = 0i128;
        for proc in &program.procs {
            find_add_delta(&shared.name, prim, &proc.body, &mut max_delta);
        }
        if max_delta == 0 {
            continue;
        }
        let fp = fixpoint_with_widening(
            Interval::single(init_val.into()),
            |iv| iv.add(Interval::new(0, max_delta)),
            usize::MAX,
        );
        if fp.lo >= 0 && fp.hi == Interval::TOP.hi {
            findings.push(Finding::info(
                module,
                "abstract",
                Some(shared.line),
                format!(
                    "interval widening on `{}` for repeated literal additions alone yielded [{}, +inf). No overflow verdict",
                    shared.name, fp.lo
                ),
            ));
        }
    }
    findings
}

fn find_add_delta(var: &str, prim: &str, stmts: &[Stmt], max_delta: &mut i128) {
    for stmt in stmts {
        if let StmtKind::OpStmt(Op::Fetch {
            place,
            kind: FetchOp::Add,
            value,
            ..
        })
        | StmtKind::Let {
            rhs:
                Rhs::Op(Op::Fetch {
                    place,
                    kind: FetchOp::Add,
                    value,
                    ..
                }),
            ..
        } = &stmt.kind
        {
            if place.name == var {
                if let Some(d) = scalar::literal(prim, value) {
                    *max_delta = (*max_delta).max(d.into());
                }
            }
        }
        for child in stmt.children() {
            find_add_delta(var, prim, child, max_delta);
        }
    }
}
