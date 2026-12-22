//! Cousot-style interval abstract interpretation wired directly to
//! `danger_rt::engines::abstract_interp::{Interval, fixpoint_with_widening}`.

use danger_rt::engines::abstract_interp::{fixpoint_with_widening, Interval};

use crate::ast::{FetchOp, Op, Program, Rhs, SharedKind, Stmt, StmtKind};
use crate::formal::Finding;
use crate::lexer::render;

pub fn analyze(module: &str, program: &Program) -> Vec<Finding> {
    let mut findings = Vec::new();
    for shared in &program.shared {
        let SharedKind::Atomic { prim } = &shared.kind else { continue };
        if !matches!(prim.as_str(), "u64" | "usize" | "u32" | "u16" | "u8") {
            continue;
        }
        let Ok(init_val) = render(&shared.init).trim().parse::<i128>() else {
            continue;
        };
        let mut max_delta = 0i128;
        for proc in &program.procs {
            find_add_delta(&shared.name, &proc.body, &mut max_delta);
        }
        if max_delta == 0 {
            continue;
        }
        let fp = fixpoint_with_widening(
            Interval::single(init_val),
            |iv| iv.add(Interval::new(0, max_delta)),
            16,
        );
        if fp.lo >= 0 && fp.hi == Interval::TOP.hi {
            findings.push(Finding::info(
                module,
                "abstract",
                Some(shared.line),
                format!(
                    "interval widening on `{}` yielded [{}, +inf); add a bound check to rule out overflow",
                    shared.name, fp.lo
                ),
            ));
        } else if fp.fits_u64() {
            findings.push(Finding::pass(
                module,
                "abstract",
                Some(shared.line),
                format!("interval fixpoint on `{}` proved within u64: [{}, {}]", shared.name, fp.lo, fp.hi),
            ));
        }
    }
    findings
}

fn find_add_delta(var: &str, stmts: &[Stmt], max_delta: &mut i128) {
    for stmt in stmts {
        if let StmtKind::OpStmt(Op::Fetch { place, kind: FetchOp::Add, value, .. })
        | StmtKind::Let {
            rhs: Rhs::Op(Op::Fetch { place, kind: FetchOp::Add, value, .. }),
            ..
        } = &stmt.kind
        {
            if place.name == var {
                if let Ok(d) = render(value).trim().parse::<i128>() {
                    *max_delta = (*max_delta).max(d);
                }
            }
        }
        for child in stmt.children() {
            find_add_delta(var, child, max_delta);
        }
    }
}
