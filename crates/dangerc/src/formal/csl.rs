//! Lexical lock framing. ResourceHeap checks exclusive permission for each
//! named mutex, including inside nested scopes. Rust borrows are not modeled.
use danger_rt::engines::csl_engine::{Frac, ResourceHeap};
use std::collections::HashSet;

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
    if mutexes.is_empty() {
        return findings;
    }

    let mut regions = 0;
    for proc in &program.procs {
        let mut heap = ResourceHeap::new();
        if let Err((line, err)) = check(&proc.body, &mutexes, &mut heap, &mut regions) {
            findings.push(Finding::error(
                module,
                "csl",
                Some(line),
                format!("CSL error in `{}`: {err}", proc.name),
            ));
        }
    }
    if regions > 0 && findings.is_empty() {
        findings.push(Finding::pass(
            module,
            "csl",
            None,
            format!("exclusive lock permissions checked in {regions} lexical lock region(s)"),
        ));
    }
    findings
}

fn check(
    stmts: &[Stmt],
    mutexes: &HashSet<&str>,
    heap: &mut ResourceHeap,
    regions: &mut usize,
) -> Result<(), (u32, String)> {
    for stmt in stmts {
        let at = |err| (stmt.line, err);
        if let StmtKind::Lock { lock, body, .. } = &stmt.kind {
            if !mutexes.contains(lock.as_str()) {
                return Err(at(format!("unknown mutex `{lock}`")));
            }
            heap.acquire(lock, Frac::FULL).map_err(at)?;
            *regions += 1;
            check(body, mutexes, heap, regions)?;
            heap.release(lock).map_err(at)?;
            continue;
        }
        if let StmtKind::OpStmt(op) = &stmt.kind {
            if let Some(place) = op.place() {
                if mutexes.contains(place.name.as_str()) {
                    heap.check_write(&place.name).map_err(at)?;
                }
            }
        }
        for child in stmt.children() {
            check(child, mutexes, heap, regions)?;
        }
    }
    Ok(())
}
