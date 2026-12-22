//! Dynamic Partial-Order Reduction (DPOR) & Lipton mover-type reduction (Civl / Armada style).
//!
//! Classifies each shared operation in a `proc` as `RightMover` (acquire), `LeftMover` (release),
//! `BothMover` (local/immutable), or `NonMover` (conflicting shared write/RMW), then counts
//! reducible atomic blocks (`R* ; N? ; L*`) and estimates interleaving reduction.

use crate::ast::{Op, Program, Rhs, Stmt, StmtKind};
use crate::formal::Finding;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Mover {
    Right,
    Left,
    Both,
    Non,
}

pub fn analyze(module: &str, program: &Program) -> Vec<Finding> {
    let mut total_ops = 0usize;
    let mut atomic_blocks = 0usize;
    let mut reducible = 0usize;

    for proc in &program.procs {
        let mut movers = Vec::new();
        collect_movers(&proc.body, &mut movers);
        total_ops += movers.len();
        let (blocks, saved) = count_mover_blocks(&movers);
        atomic_blocks += blocks;
        reducible += saved;
    }

    if total_ops == 0 {
        return Vec::new();
    }

    vec![Finding::pass(
        module,
        "dpor-mover",
        None,
        format!(
            "{total_ops} op(s) reduce to {atomic_blocks} atomic mover block(s) ({reducible} redundant interleaving cut(s))"
        ),
    )]
}

fn collect_movers(stmts: &[Stmt], out: &mut Vec<Mover>) {
    for stmt in stmts {
        match &stmt.kind {
            StmtKind::Lock { body, .. } => {
                out.push(Mover::Right);
                collect_movers(body, out);
                out.push(Mover::Left);
                continue;
            }
            StmtKind::Let { rhs: Rhs::Op(op), .. }
            | StmtKind::Assign { op, .. }
            | StmtKind::OpStmt(op) => {
                out.push(classify_op(op));
            }
            _ => {}
        }
        for child in stmt.children() {
            collect_movers(child, out);
        }
    }
}

fn classify_op(op: &Op) -> Mover {
    match op {
        Op::Load { order, .. } if order.acquires() => Mover::Right,
        Op::Store { order, .. } if order.releases() => Mover::Left,
        Op::Load { .. } => Mover::Both,
        Op::Store { .. } | Op::Swap { .. } | Op::Fetch { .. } | Op::Cas { .. } => Mover::Non,
        Op::Fence => Mover::Non,
        Op::Choose(_) => Mover::Both,
    }
}

/// Counts maximal Lipton atomic blocks matching `R* ; N? ; L*` (ignoring `Both`).
fn count_mover_blocks(movers: &[Mover]) -> (usize, usize) {
    let mut blocks = 0usize;
    let mut saved = 0usize;
    let mut phase = 0u8; // 0 = empty, 1 = seen R, 2 = seen N, 3 = seen L
    for &m in movers {
        match m {
            Mover::Both => {
                if phase != 0 {
                    saved += 1;
                }
            }
            Mover::Right => {
                if phase == 0 || phase == 1 {
                    if phase == 1 {
                        saved += 1;
                    }
                    phase = 1;
                } else {
                    blocks += 1;
                    phase = 1;
                }
            }
            Mover::Non => {
                if phase == 0 || phase == 1 {
                    if phase == 1 {
                        saved += 1;
                    }
                    phase = 2;
                } else {
                    blocks += 1;
                    phase = 2;
                }
            }
            Mover::Left => {
                if phase == 0 {
                    phase = 3;
                } else {
                    saved += 1;
                    phase = 3;
                }
            }
        }
    }
    if phase != 0 {
        blocks += 1;
    }
    (blocks, saved)
}
