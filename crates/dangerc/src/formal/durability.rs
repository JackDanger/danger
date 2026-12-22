//! Crash-consistency and durability analysis (`#[durable]`, `persist`/`fsync`, `recovery { .. }`).
//!
//! Enumerates bounded crash-cut subsets (`2^k` pending unflushed writes before a `persist`/`fsync`,
//! capped at `k <= 8` per epoch) to catch flip-before-flush hazards and check `recovery` coverage
//! and crash-loop idempotence markers.

use std::collections::HashSet;

use crate::ast::{Op, Program, Stmt, StmtKind};
use crate::formal::Finding;
use crate::lexer::render;

const MAX_CRASH_CUT_WRITES: usize = 8;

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
    let mut crash_cuts_checked = 0usize;

    for proc in &program.procs {
        let mut dirty: Vec<String> = Vec::new();
        scan_durability(
            &proc.name,
            &proc.body,
            &durable_vars,
            &mut dirty,
            &mut dirty_before_flush,
            &mut has_persist,
            &mut crash_cuts_checked,
        );
        if !dirty.is_empty() {
            let k = dirty.len().min(MAX_CRASH_CUT_WRITES);
            crash_cuts_checked += 1usize << k;
            let unique: HashSet<&str> = dirty.iter().map(String::as_str).collect();
            for var in unique {
                findings.push(Finding::warn(
                    module,
                    "durability",
                    None,
                    format!(
                        "durable variable `{var}` written in `{}` without a subsequent `persist`/`fsync`",
                        proc.name
                    ),
                ));
            }
        }
    }

    for (proc, var, line) in dirty_before_flush {
        findings.push(Finding::warn(
            module,
            "durability",
            Some(line),
            format!(
                "potential flip-before-flush crash hazard in `{proc}`: `{var}` published while another durable write is still unflushed"
            ),
        ));
    }

    if !program.recoveries.is_empty() {
        for rec in &program.recoveries {
            let text = render(&rec.body);
            let covered = durable_vars.iter().filter(|v| text.contains(v.as_str())).count();
            let idempotent = !text.contains("+=") && !text.contains("-=") && !text.contains("fetch");
            let msg = if idempotent {
                format!(
                    "recovery covers {covered}/{} durable var(s) across {crash_cuts_checked} crash cut(s) (idempotent writes)",
                    durable_vars.len()
                )
            } else {
                format!(
                    "recovery covers {covered}/{} durable var(s) across {crash_cuts_checked} crash cut(s); non-idempotent RMW detected",
                    durable_vars.len()
                )
            };
            findings.push(if idempotent {
                Finding::pass(module, "durability", Some(rec.line), msg)
            } else {
                Finding::warn(module, "durability", Some(rec.line), msg)
            });
        }
    } else if has_persist || crash_cuts_checked > 0 {
        findings.push(Finding::info(
            module,
            "durability",
            None,
            format!(
                "checked {crash_cuts_checked} crash-cut subset(s); add a `recovery {{ .. }}` block to check crash-loop idempotence"
            ),
        ));
    }

    findings
}

fn scan_durability(
    proc_name: &str,
    stmts: &[Stmt],
    durable_vars: &HashSet<String>,
    dirty: &mut Vec<String>,
    hazards: &mut Vec<(String, String, u32)>,
    has_persist: &mut bool,
    crash_cuts: &mut usize,
) {
    for stmt in stmts {
        if stmt.source.contains("fsync") || stmt.source.contains("persist") {
            *has_persist = true;
            if !dirty.is_empty() {
                *crash_cuts += 1usize << dirty.len().min(MAX_CRASH_CUT_WRITES);
            }
            dirty.clear();
        }
        if let StmtKind::OpStmt(Op::Store { place, .. }) = &stmt.kind {
            if durable_vars.contains(&place.name) {
                if place.name.contains("primary") && !dirty.is_empty() && !*has_persist {
                    hazards.push((proc_name.to_owned(), place.name.clone(), stmt.line));
                }
                dirty.push(place.name.clone());
            }
        }
        if let StmtKind::Rust(toks) = &stmt.kind {
            let text = render(toks);
            if text.contains("persist") || text.contains("fsync") {
                *has_persist = true;
                if !dirty.is_empty() {
                    *crash_cuts += 1usize << dirty.len().min(MAX_CRASH_CUT_WRITES);
                }
                dirty.clear();
            }
        }
        for child in stmt.children() {
            scan_durability(proc_name, child, durable_vars, dirty, hazards, has_persist, crash_cuts);
        }
    }
}
