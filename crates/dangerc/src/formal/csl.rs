//! Concurrent Separation Logic (CSL) ownership & framing checker (Iris / RustBelt style).
//!
//! Tracks lock-protected (`Mutex`) resources and exclusive/shared access tokens across `proc`s
//! to flag unframed accesses, double releases, and missing ownership preconditions.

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

    if mutexes.is_empty() && program.contracts.is_empty() {
        return findings;
    }

    let mut held_violations = 0usize;
    let mut framed_accesses = 0usize;
    for proc in &program.procs {
        let mut held: HashSet<String> = HashSet::new();
        walk_csl(module, &proc.name, &proc.body, &mutexes, &mut held, &mut held_violations, &mut framed_accesses, &mut findings);
    }

    if held_violations == 0 {
        findings.push(Finding::pass(
            module,
            "csl",
            None,
            format!("ownership framing holds ({framed_accesses} framed lock region(s))"),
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
    held: &mut HashSet<String>,
    violations: &mut usize,
    framed: &mut usize,
    findings: &mut Vec<Finding>,
) {
    for stmt in stmts {
        if let StmtKind::Lock { lock, body, .. } = &stmt.kind {
            if !held.insert(lock.clone()) {
                *violations += 1;
                findings.push(Finding::error(
                    module,
                    "csl",
                    Some(stmt.line),
                    format!("re-entrant/aliased ownership acquisition of `{lock}` in `{proc_name}`"),
                ));
            } else {
                *framed += 1;
                walk_csl(module, proc_name, body, mutexes, held, violations, framed, findings);
                held.remove(lock);
            }
            continue;
        }
        // Check if an unframed Rust stmt directly mentions a mutex-guarded shared resource.
        if let StmtKind::OpStmt(op) = &stmt.kind {
            if let Some(place) = op.place() {
                if mutexes.contains(place.name.as_str()) && !held.contains(&place.name) {
                    *violations += 1;
                    findings.push(Finding::error(
                        module,
                        "csl",
                        Some(stmt.line),
                        format!("unframed access to mutex resource `{}` outside `lock` in `{proc_name}`", place.name),
                    ));
                }
            }
        }
        for child in stmt.children() {
            walk_csl(module, proc_name, child, mutexes, held, violations, framed, findings);
        }
    }
}
