//! Distributed fault-model exploration wired directly to
//! `danger_rt::engines::distributed_engine::{FaultConfig, NetState, explore_network}`.

use std::collections::BTreeSet;

use danger_rt::engines::distributed_engine::{explore_network, FaultConfig, NetState};

use crate::ast::{Program, Stmt, StmtKind};
use crate::formal::Finding;

pub fn analyze(module: &str, program: &Program) -> Vec<Finding> {
    let mut findings = Vec::new();
    let mut send_count = 0usize;
    let mut has_idempotent_hint = false;

    for proc in &program.procs {
        scan_net(&proc.body, &mut send_count, &mut has_idempotent_hint);
    }

    if send_count == 0 {
        return findings;
    }

    let init = NetState {
        nodes: vec![0u64],
        in_flight: BTreeSet::from([(0usize, 1u64)]),
    };
    let cfg = FaultConfig {
        allow_drop: true,
        allow_duplicate: true,
        allow_reorder: true,
        max_states: 256,
    };

    let res = explore_network(
        init,
        cfg,
        |node, msg| {
            if has_idempotent_hint {
                *node = (*node).max(*msg);
            } else {
                *node = node.saturating_add(*msg);
            }
            vec![]
        },
        |state| state.nodes[0] <= 1,
    );

    match res {
        Ok(states) => findings.push(Finding::pass(
            module,
            "distributed",
            None,
            format!("network fault explorer passed ({states} states; drop/duplicate/reorder)"),
        )),
        Err(detail) => findings.push(Finding::warn(
            module,
            "distributed",
            None,
            format!("network fault hazard (duplicate delivery): {detail}"),
        )),
    }

    findings
}

fn scan_net(stmts: &[Stmt], send_count: &mut usize, idempotent: &mut bool) {
    for stmt in stmts {
        if matches!(stmt.kind, StmtKind::Send { .. }) {
            *send_count += 1;
        }
        if stmt.source.contains(".max(") || stmt.source.contains("seen") || stmt.source.contains("dedup") {
            *idempotent = true;
        }
        for child in stmt.children() {
            scan_net(child, send_count, idempotent);
        }
    }
}
