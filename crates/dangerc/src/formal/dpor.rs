//! Static mover candidates from the syntactic cross-process conflict map.
//!
//! Builds a per-location read/write conflict map across all `proc`s. A load is promoted to
//! `BothMover` only when no other process writes that location (or when it is strictly local);
//! otherwise it is classified conservatively using its atomic ordering. Counts maximal atomic
//! mover blocks matching `R* ; N? ; L*`.

use std::collections::{HashMap, HashSet};

use crate::ast::{Op, Program, Rhs, Stmt, StmtKind};
use crate::formal::Finding;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Mover {
    Right,
    Left,
    Both,
    Non,
}

#[derive(Debug, Clone)]
struct TaggedOp {
    var: Option<String>,
    writes: bool,
    mover: Mover,
}

pub fn analyze(module: &str, program: &Program) -> Vec<Finding> {
    let mut writers: HashMap<String, HashSet<String>> = HashMap::new();
    let mut indexed: HashSet<String> = HashSet::new();
    let mut per_proc: Vec<(&str, Vec<TaggedOp>)> = Vec::new();

    for proc in &program.procs {
        let mut ops = Vec::new();
        collect_movers(&proc.body, &mut ops);
        let is_idx = proc.index.is_some();
        for op in &ops {
            if let Some(var) = &op.var {
                if op.writes {
                    writers
                        .entry(var.clone())
                        .or_default()
                        .insert(proc.name.clone());
                }
                if is_idx {
                    indexed.insert(var.clone());
                }
            }
        }
        per_proc.push((&proc.name, ops));
    }

    let mut total_ops = 0usize;
    let mut atomic_blocks = 0usize;
    let mut reducible = 0usize;
    let mut conflict_free_both = 0usize;

    for (proc_name, ops) in &per_proc {
        let refined: Vec<Mover> = ops
            .iter()
            .map(|op| {
                let is_conflict_free = op.var.as_deref().is_some_and(|v| {
                    !indexed.contains(v)
                        && writers
                            .get(v)
                            .is_none_or(|ws| ws.iter().all(|w| w == proc_name))
                });
                if is_conflict_free && !op.writes {
                    conflict_free_both += 1;
                    Mover::Both
                } else {
                    op.mover
                }
            })
            .collect();
        total_ops += refined.len();
        let (blocks, saved) = count_mover_blocks(&refined);
        atomic_blocks += blocks;
        reducible += saved;
    }

    if total_ops == 0 {
        return Vec::new();
    }

    vec![Finding::info(
        module,
        "dpor-mover",
        None,
        format!(
            "static mover candidates for {total_ops} op(s): {atomic_blocks} block(s), {reducible} potential cut(s), {conflict_free_both} both-mover"
        ),
    )]
}

fn collect_movers(stmts: &[Stmt], out: &mut Vec<TaggedOp>) {
    for stmt in stmts {
        match &stmt.kind {
            StmtKind::Lock { lock, body, .. } => {
                out.push(TaggedOp {
                    var: Some(lock.clone()),
                    writes: true,
                    mover: Mover::Right,
                });
                collect_movers(body, out);
                out.push(TaggedOp {
                    var: Some(lock.clone()),
                    writes: true,
                    mover: Mover::Left,
                });
                continue;
            }
            StmtKind::Let {
                rhs: Rhs::Op(op), ..
            }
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

fn classify_op(op: &Op) -> TaggedOp {
    match op {
        Op::Load { place, order, .. } if order.acquires() => TaggedOp {
            var: Some(place.name.clone()),
            writes: false,
            mover: Mover::Right,
        },
        Op::Store { place, order, .. } if order.releases() => TaggedOp {
            var: Some(place.name.clone()),
            writes: true,
            mover: Mover::Left,
        },
        Op::Load { place, .. } => TaggedOp {
            var: Some(place.name.clone()),
            writes: false,
            mover: Mover::Non,
        },
        Op::Store { place, .. }
        | Op::Swap { place, .. }
        | Op::Fetch { place, .. }
        | Op::Cas { place, .. } => TaggedOp {
            var: Some(place.name.clone()),
            writes: true,
            mover: Mover::Non,
        },
        Op::Fence => TaggedOp {
            var: None,
            writes: true,
            mover: Mover::Non,
        },
        Op::Choose(_) => TaggedOp {
            var: None,
            writes: false,
            mover: Mover::Both,
        },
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
