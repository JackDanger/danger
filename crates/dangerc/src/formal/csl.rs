//! Concurrent Separation Logic (CSL) ownership & framing wired directly to
//! `danger_rt::engines::csl_engine::{Frac, ResourceHeap, BorrowStack, BorrowKind}`.

use std::collections::HashSet;

use danger_rt::engines::csl_engine::{BorrowKind, BorrowStack, Frac, ResourceHeap};

use crate::ast::{Program, SharedKind, Stmt, StmtKind};
use crate::formal::Finding;

pub fn analyze(module: &str, program: &Program) -> Vec<Finding> {
    let mut findings = Vec::new();
    let mutexes: HashSet<&str> = program
        .shared
        .iter()
        .filter(|s| matches!(s.kind, SharedKind::Mutex { .. }))
        .map(|s| s.name.as_str())
        .collect();

    if mutexes.is_empty() && program.contracts.is_empty() {
        return findings;
    }

    let mut violations = 0usize;
    let mut framed_regions = 0usize;

    for proc in &program.procs {
        let mut heap = ResourceHeap::new();
        let mut stack = BorrowStack::new(0);
        let mut next_tag = 1u64;
        walk_csl(
            module,
            &proc.name,
            &proc.body,
            &mutexes,
            &mut heap,
            &mut stack,
            &mut next_tag,
            &mut violations,
            &mut framed_regions,
            &mut findings,
        );
    }

    if violations == 0 {
        findings.push(Finding::pass(
            module,
            "csl",
            None,
            format!("CSL ResourceHeap + BorrowStack verified ({framed_regions} framed lock region(s))"),
        ));
    }

    findings
}

#[allow(clippy::too_many_arguments)]
fn walk_csl(
    module: &str,
    proc_name: &str,
    stmts: &[Stmt],
    mutexes: &HashSet<&str>,
    heap: &mut ResourceHeap,
    stack: &mut BorrowStack,
    next_tag: &mut u64,
    violations: &mut usize,
    framed: &mut usize,
    findings: &mut Vec<Finding>,
) {
    for stmt in stmts {
        if let StmtKind::Lock { lock, body, .. } = &stmt.kind {
            let tag = *next_tag;
            *next_tag += 1;
            if let Err(err) = heap.acquire(lock, Frac::FULL) {
                *violations += 1;
                findings.push(Finding::error(
                    module,
                    "csl",
                    Some(stmt.line),
                    format!("CSL error in `{proc_name}`: {err}"),
                ));
                continue;
            }
            if let Err(err) = stack.reborrow(0, tag, BorrowKind::Unique) {
                *violations += 1;
                findings.push(Finding::error(
                    module,
                    "csl",
                    Some(stmt.line),
                    format!("Stacked Borrows error in `{proc_name}`: {err}"),
                ));
            }
            *framed += 1;
            walk_csl(module, proc_name, body, mutexes, heap, stack, next_tag, violations, framed, findings);
            if let Err(err) = heap.release(lock) {
                *violations += 1;
                findings.push(Finding::error(
                    module,
                    "csl",
                    Some(stmt.line),
                    format!("CSL release error in `{proc_name}`: {err}"),
                ));
            }
            continue;
        }
        if let StmtKind::OpStmt(op) = &stmt.kind {
            if let Some(place) = op.place() {
                if mutexes.contains(place.name.as_str()) {
                    if let Err(err) = heap.check_write(&place.name) {
                        *violations += 1;
                        findings.push(Finding::error(
                            module,
                            "csl",
                            Some(stmt.line),
                            format!("unframed access in `{proc_name}`: {err}"),
                        ));
                    }
                }
            }
        }
        for child in stmt.children() {
            walk_csl(module, proc_name, child, mutexes, heap, stack, next_tag, violations, framed, findings);
        }
    }
}
