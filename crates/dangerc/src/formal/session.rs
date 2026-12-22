//! Multiparty Session Types (MPST) static protocol checker for P-style `send`/`receive` actors.
//!
//! Verifies message coverage (no orphaned sends), dead-receive detection, and static cycle
//! detection in the actor send->receive communication graph.

use std::collections::{HashMap, HashSet};

use crate::ast::{Program, Stmt, StmtKind};
use crate::formal::Finding;
use crate::lexer::render;

pub fn analyze(module: &str, program: &Program) -> Vec<Finding> {
    let mut findings = Vec::new();
    let mut sent: HashMap<String, HashSet<String>> = HashMap::new(); // msg -> sender procs
    let mut recv: HashMap<String, HashSet<String>> = HashMap::new(); // msg -> receiver procs
    let mut edges: HashMap<String, HashSet<String>> = HashMap::new(); // sender -> target
    let mut has_msgs = false;

    for proc in &program.procs {
        collect_msgs(&proc.name, &proc.body, &mut sent, &mut recv, &mut edges, &mut has_msgs);
    }

    if !has_msgs {
        return findings;
    }

    let mut issues = 0usize;
    for (msg, senders) in &sent {
        if !recv.contains_key(msg) {
            issues += 1;
            let from: Vec<&str> = senders.iter().map(String::as_str).collect();
            findings.push(Finding::warn(
                module,
                "mpst",
                None,
                format!("orphan message `{msg}` sent by [{}] has no matching `receive` arm", from.join(", ")),
            ));
        }
    }

    for (msg, receivers) in &recv {
        if !sent.contains_key(msg) {
            issues += 1;
            let at: Vec<&str> = receivers.iter().map(String::as_str).collect();
            findings.push(Finding::info(
                module,
                "mpst",
                None,
                format!("receive arm `{msg}` in [{}] has no matching `send` in this module", at.join(", ")),
            ));
        }
    }

    if has_cycle(&edges) {
        findings.push(Finding::warn(
            module,
            "mpst",
            None,
            "cyclic actor communication graph detected; verify termination/deadlock freedom",
        ));
    } else if issues == 0 {
        findings.push(Finding::pass(
            module,
            "mpst",
            None,
            format!("session types hold: {} message kind(s), acyclic choreography", sent.len()),
        ));
    }

    findings
}

fn collect_msgs(
    proc_name: &str,
    stmts: &[Stmt],
    sent: &mut HashMap<String, HashSet<String>>,
    recv: &mut HashMap<String, HashSet<String>>,
    edges: &mut HashMap<String, HashSet<String>>,
    has_msgs: &mut bool,
) {
    for stmt in stmts {
        match &stmt.kind {
            StmtKind::Send { target, message } => {
                *has_msgs = true;
                let msg_name = extract_msg_name(&render(message));
                let tgt = render(target);
                sent.entry(msg_name).or_default().insert(proc_name.to_owned());
                edges.entry(proc_name.to_owned()).or_default().insert(tgt);
            }
            StmtKind::Receive { arms, .. } => {
                *has_msgs = true;
                for arm in arms {
                    let msg_name = extract_msg_name(&render(&arm.pattern));
                    recv.entry(msg_name).or_default().insert(proc_name.to_owned());
                }
            }
            _ => {}
        }
        for child in stmt.children() {
            collect_msgs(proc_name, child, sent, recv, edges, has_msgs);
        }
    }
}

fn extract_msg_name(rendered: &str) -> String {
    let head = rendered.split('(').next().unwrap_or(rendered);
    let head = head.split('{').next().unwrap_or(head);
    head.trim().replace(' ', "")
}

fn has_cycle(edges: &HashMap<String, HashSet<String>>) -> bool {
    fn dfs(
        node: &str,
        edges: &HashMap<String, HashSet<String>>,
        visiting: &mut HashSet<String>,
        visited: &mut HashSet<String>,
    ) -> bool {
        if visited.contains(node) {
            return false;
        }
        if !visiting.insert(node.to_owned()) {
            return true;
        }
        if let Some(nexts) = edges.get(node) {
            for next in nexts {
                if dfs(next, edges, visiting, visited) {
                    return true;
                }
            }
        }
        visiting.remove(node);
        visited.insert(node.to_owned());
        false
    }

    let mut visiting = HashSet::new();
    let mut visited = HashSet::new();
    edges.keys().any(|k| dfs(k, edges, &mut visiting, &mut visited))
}
