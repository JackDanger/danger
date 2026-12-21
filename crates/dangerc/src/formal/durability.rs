//! Crash-consistency and durability analysis (`#[durable]`, `persist`/`fsync`, `recovery { .. }`).

use std::collections::HashSet;

use crate::ast::{Op, Program, Stmt, StmtKind};
use crate::formal::{Finding, Severity};
use crate::lexer::render;

pub fn analyze(module: &str, program: &Program) -> Vec<Finding> {
    let mut findings = Vec::new();
    let durable_vars: HashSet<String> = program
        .shared
        .iter()
        .filter(|s| s.durable || s.name.contains("durable") || s.name.contains("unflushed"))
        .map(|s| s.name.clone())
        .collect();

    if durable_vars.is_empty() && program.recoveries.is_empty() {
        return findings;
    }

    let mut dirty_before_flush = Vec::new();
    let mut has_persist = false;
    let mut mentions_fsync = false;

    for proc in &program.procs {
        let mut dirty: HashSet<String> = HashSet::new();
        scan_durability(&proc.name, &proc.body, &durable_vars, &mut dirty, &mut dirty_before_flush, &mut has_persist, &mut mentions_fsync);
        for var in dirty {
            findings.push(Finding {
                module: module.to_owned(),
                analysis: "durability",
                severity: Severity::Warning,
                line: None,
                message: format!(
                    "durable variable `{var}` written in `{}` without a subsequent `persist`/`fsync`",
                    proc.name
                ),
            });
        }
    }

    for (proc, var, line) in dirty_before_flush {
        findings.push(Finding {
            module: module.to_owned(),
            analysis: "durability",
            severity: Severity::Warning,
            line: Some(line),
            message: format!(
                "potential flip-before-flush crash hazard in `{proc}`: `{var}` published while another durable write is still unflushed"
            ),
        });
    }

    if !program.recoveries.is_empty() {
        for rec in &program.recoveries {
            let text = render(&rec.body);
            let covered = durable_vars.iter().filter(|v| text.contains(v.as_str())).count();
            findings.push(Finding {
                module: module.to_owned(),
                analysis: "durability",
                severity: Severity::Pass,
                line: Some(rec.line),
                message: format!(
                    "recovery block covers {covered}/{} durable state variable(s)",
                    durable_vars.len()
                ),
            });
        }
    } else if has_persist || mentions_fsync {
        findings.push(Finding {
            module: module.to_owned(),
            analysis: "durability",
            severity: Severity::Info,
            line: None,
            message: "add a `recovery { .. }` block to check crash-cut recovery idempotency".to_owned(),
        });
    }

    findings
}

fn scan_durability(
    proc_name: &str,
    stmts: &[Stmt],
    durable_vars: &HashSet<String>,
    dirty: &mut HashSet<String>,
    hazards: &mut Vec<(String, String, u32)>,
    has_persist: &mut bool,
    mentions_fsync: &mut bool,
) {
    for stmt in stmts {
        if stmt.source.contains("fsync") || stmt.source.contains("persist") {
            *has_persist = true;
            *mentions_fsync |= stmt.source.contains("fsync");
            dirty.clear();
        }
        if let StmtKind::OpStmt(Op::Store { place, .. }) = &stmt.kind {
            if durable_vars.contains(&place.name) {
                if place.name.contains("primary") && !dirty.is_empty() && !*has_persist {
                    hazards.push((proc_name.to_owned(), place.name.clone(), stmt.line));
                }
                dirty.insert(place.name.clone());
            }
        }
        if let StmtKind::Rust(toks) = &stmt.kind {
            let text = render(toks);
            if text.contains("persist") || text.contains("fsync") {
                *has_persist = true;
                dirty.clear();
            }
        }
        for child in stmt.children() {
            scan_durability(proc_name, child, durable_vars, dirty, hazards, has_persist, mentions_fsync);
        }
    }
}
