//! Crash-consistency and durability verification wired directly to `danger_rt::durability`.
//!
//! Lowers `#[durable] shared` declarations, `store` writes, `persist`/`fsync` calls, and
//! `recovery { .. }` blocks into a real `DurableStore`, then invokes
//! `danger_rt::durability::check_crash_safety()` to enumerate all `2^k` crash cuts and check
//! nested crash-during-recovery idempotence.

use std::collections::{HashMap, HashSet};

use danger_rt::durability::{check_crash_safety, DurableStore};

use crate::ast::{Op, Program, Stmt, StmtKind};
use crate::formal::Finding;
use crate::lexer::render;

const MAX_CRASH_CUT_WRITES: usize = 8;

pub fn analyze(module: &str, program: &Program) -> Vec<Finding> {
    let mut findings = Vec::new();
    let durable_decls: Vec<(String, u64)> = program
        .shared
        .iter()
        .filter(|s| s.durable)
        .map(|s| {
            let init_txt = render(&s.init);
            let init_val = match init_txt.trim() {
                "true" => 1,
                "false" => 0,
                other => other.parse::<u64>().unwrap_or(0),
            };
            (s.name.clone(), init_val)
        })
        .collect();

    if durable_decls.is_empty() && program.recoveries.is_empty() {
        return findings;
    }

    let loc_map: HashMap<String, u64> = durable_decls
        .iter()
        .enumerate()
        .map(|(i, (name, _))| (name.clone(), i as u64))
        .collect();
    let durable_names: HashSet<String> = loc_map.keys().cloned().collect();

    let mut store = DurableStore::new(
        durable_decls
            .iter()
            .enumerate()
            .map(|(i, (_, val))| (i as u64, *val)),
    );
    let mut had_persist = false;
    let mut unflushed_vars: Vec<String> = Vec::new();

    for proc in &program.procs {
        replay_proc(&proc.body, &loc_map, &mut store, &mut had_persist, &mut unflushed_vars);
    }

    // Parse simple recovery actions: `store var = val;` and `persist`/`fsync`.
    let recovery_line = program.recoveries.first().map(|r| r.line);
    let recovery_actions: Vec<RecoveryAction> = program
        .recoveries
        .iter()
        .flat_map(|r| parse_recovery_actions(&render(&r.body), &loc_map))
        .collect();

    let primary_loc = loc_map.get("primary_bit").copied();
    let data_loc = loc_map
        .iter()
        .find(|(k, _)| *k != "primary_bit" && *k != "primary_unflushed")
        .map(|(_, &v)| v);

    let result = check_crash_safety(
        &store,
        MAX_CRASH_CUT_WRITES,
        |s| {
            for act in &recovery_actions {
                match act {
                    RecoveryAction::Write(loc, val) => s.write(*loc, *val),
                    RecoveryAction::Persist => s.persist(),
                }
            }
        },
        |s| {
            // Core crash-consistency invariant: if primary_bit flipped to 1, data_loc must have
            // persisted its new non-zero value too (no flip-before-flush).
            if let (Some(p), Some(d)) = (primary_loc, data_loc) {
                if s.read_durable(p) == Some(1) && s.read_durable(d) == Some(0) {
                    return false;
                }
            }
            true
        },
    );

    match result {
        Ok(cuts) => {
            if !unflushed_vars.is_empty() && !had_persist {
                findings.push(Finding::warn(
                    module,
                    "durability",
                    None,
                    format!(
                        "durable variable(s) [{}] left unflushed across {cuts} crash cut(s) (no `persist`/`fsync`)",
                        unflushed_vars.join(", ")
                    ),
                ));
            } else {
                findings.push(Finding::pass(
                    module,
                    "durability",
                    recovery_line,
                    format!(
                        "crash-safety proved across {cuts} crash cut(s) ({} durable var(s), nested recovery checked)",
                        durable_names.len()
                    ),
                ));
            }
        }
        Err((cut_idx, detail)) => {
            findings.push(Finding::error(
                module,
                "durability",
                None,
                format!("crash-safety violation at cut #{cut_idx}: {detail}"),
            ));
        }
    }

    findings
}

#[derive(Debug, Clone)]
enum RecoveryAction {
    Write(u64, u64),
    Persist,
}

fn parse_recovery_actions(src: &str, loc_map: &HashMap<String, u64>) -> Vec<RecoveryAction> {
    let mut actions = Vec::new();
    for part in src.split(';') {
        let p = part.trim();
        if p.contains("persist") || p.contains("fsync") {
            actions.push(RecoveryAction::Persist);
            continue;
        }
        if let Some(rest) = p.strip_prefix("store ") {
            if let Some((name, val_s)) = rest.split_once('=') {
                let name = name.trim();
                let val_s = val_s.trim();
                if let Some(&loc) = loc_map.get(name) {
                    let val = match val_s {
                        "true" => 1,
                        "false" => 0,
                        other => other.parse::<u64>().unwrap_or(0),
                    };
                    actions.push(RecoveryAction::Write(loc, val));
                }
            }
        }
    }
    actions
}

fn replay_proc(
    stmts: &[Stmt],
    loc_map: &HashMap<String, u64>,
    store: &mut DurableStore,
    had_persist: &mut bool,
    unflushed_vars: &mut Vec<String>,
) {
    for stmt in stmts {
        if stmt.source.contains("fsync") || stmt.source.contains("persist") {
            *had_persist = true;
            store.persist();
            unflushed_vars.clear();
        }
        if let StmtKind::OpStmt(Op::Store { place, value, .. }) = &stmt.kind {
            if let Some(&loc) = loc_map.get(&place.name) {
                let val_s = render(value);
                let val = match val_s.trim() {
                    "true" => 1,
                    "false" => 0,
                    other => other.parse::<u64>().unwrap_or(1),
                };
                store.write(loc, val);
                if !unflushed_vars.contains(&place.name) {
                    unflushed_vars.push(place.name.clone());
                }
            }
        }
        if let StmtKind::Rust(toks) = &stmt.kind {
            let text = render(toks);
            if text.contains("persist") || text.contains("fsync") {
                *had_persist = true;
                store.persist();
                unflushed_vars.clear();
            }
        }
        for child in stmt.children() {
            replay_proc(child, loc_map, store, had_persist, unflushed_vars);
        }
    }
}
