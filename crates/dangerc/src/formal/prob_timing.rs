//! Structural path lengths and potential secret-dependent branches. The AST
//! does not assign probabilities, hardware latencies or speculative windows.

use std::collections::BTreeMap;

use danger_rt::engines::prob_timed::wcet_dag;
use danger_rt::engines::security_engine::check_non_interference;

use super::{scalar, Finding};
use crate::ast::{Op, Program, Rhs, SharedKind, Stmt, StmtKind};
use crate::lexer::Token;

pub fn analyze(module: &str, program: &Program) -> Vec<Finding> {
    let mut findings = Vec::new();
    let secrets: BTreeMap<_, _> = program
        .shared
        .iter()
        .filter_map(|s| {
            let SharedKind::Atomic { prim } = &s.kind else {
                return None;
            };
            let name = s.name.to_ascii_lowercase();
            let candidate = name
                .split('_')
                .any(|word| matches!(word, "secret" | "nonce" | "password"))
                || name.contains("priv_key");
            candidate.then_some((s.name.clone(), prim.clone()))
        })
        .collect();

    for proc in &program.procs {
        if !secrets.is_empty() {
            scan(
                module,
                &proc.name,
                &proc.body,
                secrets.clone(),
                &mut findings,
            );
        }
        let mut edges = Vec::new();
        let mut nodes = 1;
        let Some(end) = path(&proc.body, 0, &mut nodes, &mut edges) else {
            continue;
        };
        if edges.len() >= nodes {
            if let Some(steps) = wcet_dag(nodes, 0, end, &edges) {
                findings.push(Finding::info(module, "timing", Some(proc.line),
                    format!("longest syntactic path in `{}`: {steps} unit-cost statements (no execution-time bound)", proc.name)));
            }
        }
    }
    findings
}

// Build a DAG only for acyclic control flow. Each condition counts once;
// the paths through its two arms merge at a zero-cost join.
fn path(
    stmts: &[Stmt],
    mut at: usize,
    nodes: &mut usize,
    edges: &mut Vec<(usize, usize, u64)>,
) -> Option<usize> {
    for stmt in stmts {
        let next = *nodes;
        *nodes += 1;
        edges.push((at, next, 1));
        at = match &stmt.kind {
            StmtKind::If {
                then, otherwise, ..
            } => {
                let yes = path(then, next, nodes, edges)?;
                let no = path(otherwise.as_deref().unwrap_or_default(), next, nodes, edges)?;
                let join = *nodes;
                *nodes += 1;
                edges.extend([(yes, join, 0), (no, join, 0)]);
                join
            }
            StmtKind::Let { .. } | StmtKind::Assign { .. } | StmtKind::OpStmt(_) => next,
            _ => return None,
        };
    }
    Some(at)
}

fn scan(
    module: &str,
    proc: &str,
    stmts: &[Stmt],
    mut sources: BTreeMap<String, String>,
    findings: &mut Vec<Finding>,
) {
    for stmt in stmts {
        match &stmt.kind {
            StmtKind::Let { name, rhs, .. } => {
                let source = match rhs {
                    Rhs::Op(Op::Load {
                        place, until: None, ..
                    }) if place.index.is_none() => sources.get(&place.name).cloned(),
                    Rhs::Expr(expr) if expr.len() == 1 => sources.get(&expr[0].text).cloned(),
                    _ => None,
                };
                sources.remove(name);
                if let Some(ty) = source {
                    sources.insert(name.clone(), ty);
                }
            }
            StmtKind::Assign { name, .. } => {
                sources.remove(name);
            }
            StmtKind::If { cond, .. } => {
                if let [var, op, rhs] = cond.as_slice() {
                    if let Some(ty) = sources.get(&var.text) {
                        if let Some(witness) = distinguish(ty, op, rhs) {
                            findings.push(Finding::warn(module, "const-time", Some(stmt.line), format!(
                                "if `{}` is a secret input to this branch in `{proc}`, {witness}. Input sensitivity only; reachability is unknown",
                                var.text
                            )));
                        }
                    }
                }
            }
            _ => {}
        }
        for child in stmt.children() {
            scan(module, proc, child, sources.clone(), findings);
        }
    }
}

// A witness concerns only the actual comparison with the actual literal.
// Name-based secret selection is a heuristic, so it cannot fail a normal check.
fn distinguish(ty: &str, op: &Token, rhs: &Token) -> Option<String> {
    let limit = scalar::maximum(ty)?;
    let k = scalar::literal(ty, std::slice::from_ref(rhs))?;
    let compare: fn(u64, u64) -> bool = match op.text.as_str() {
        "==" => |x, y| x == y,
        "!=" => |x, y| x != y,
        ">" => |x, y| x > y,
        "<" => |x, y| x < y,
        ">=" => |x, y| x >= y,
        "<=" => |x, y| x <= y,
        _ => return None,
    };
    check_non_interference(&[()], &[0, k, limit], |_, &x| compare(x, k)).err()
}
