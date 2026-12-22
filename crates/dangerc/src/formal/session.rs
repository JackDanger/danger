//! Multiparty Session Types (MPST) verification wired directly to
//! `danger_rt::engines::mpst_engine::{GlobalType, are_dual, project}`.

use std::collections::{HashMap, HashSet};

use danger_rt::engines::mpst_engine::{are_dual, project, GlobalType};

use crate::ast::{Program, Stmt, StmtKind};
use crate::formal::Finding;
use crate::lexer::render;

pub fn analyze(module: &str, program: &Program) -> Vec<Finding> {
    let mut findings = Vec::new();
    let mut exchanges: Vec<(String, String, String)> = Vec::new(); // (from, to, label)
    let mut sent: HashMap<String, HashSet<String>> = HashMap::new();
    let mut recv: HashMap<String, HashSet<String>> = HashMap::new();
    let mut has_msgs = false;

    for proc in &program.procs {
        collect_msgs(&proc.name, &proc.body, &mut exchanges, &mut sent, &mut recv, &mut has_msgs);
    }

    if !has_msgs {
        return findings;
    }

    // Build real GlobalType chain and run end-point projection + duality check.
    let mut global = GlobalType::End;
    for (from, to, label) in exchanges.iter().rev() {
        global = GlobalType::Send {
            from: from.clone(),
            to: to.clone(),
            label: label.clone(),
            payload: "any".to_owned(),
            cont: Box::new(global),
        };
    }

    let mut proj_err = false;
    let mut locals = HashMap::new();
    for proc in &program.procs {
        match project(&global, &proc.name) {
            Ok(lt) => {
                locals.insert(proc.name.clone(), lt);
            }
            Err(err) => {
                proj_err = true;
                findings.push(Finding::error(module, "mpst", None, format!("MPST projection error: {err}")));
            }
        }
    }

    // Check pairwise duality when exactly two roles exchange messages.
    if !proj_err && locals.len() == 2 {
        let mut iter = locals.iter();
        if let (Some((r1, t1)), Some((r2, t2))) = (iter.next(), iter.next()) {
            if !are_dual(t1, t2) {
                findings.push(Finding::warn(
                    module,
                    "mpst",
                    None,
                    format!("MPST roles `{r1}` and `{r2}` are not exact binary duals"),
                ));
            }
        }
    }

    let mut orphans = 0usize;
    for (msg, senders) in &sent {
        if !recv.contains_key(msg) {
            orphans += 1;
            let from: Vec<&str> = senders.iter().map(String::as_str).collect();
            findings.push(Finding::error(
                module,
                "mpst",
                None,
                format!("orphan message `{msg}` sent by [{}] has no matching `receive` arm", from.join(", ")),
            ));
        }
    }

    if !proj_err && orphans == 0 {
        findings.push(Finding::pass(
            module,
            "mpst",
            None,
            format!("MPST projection verified: {} exchange(s), {} role(s)", exchanges.len(), locals.len()),
        ));
    }

    findings
}

fn collect_msgs(
    proc_name: &str,
    stmts: &[Stmt],
    exchanges: &mut Vec<(String, String, String)>,
    sent: &mut HashMap<String, HashSet<String>>,
    recv: &mut HashMap<String, HashSet<String>>,
    has_msgs: &mut bool,
) {
    for stmt in stmts {
        match &stmt.kind {
            StmtKind::Send { target, message } => {
                *has_msgs = true;
                let label = extract_msg_name(&render(message));
                let tgt = render(target).trim().to_owned();
                exchanges.push((proc_name.to_owned(), tgt, label.clone()));
                sent.entry(label).or_default().insert(proc_name.to_owned());
            }
            StmtKind::Receive { arms, .. } => {
                *has_msgs = true;
                for arm in arms {
                    let label = extract_msg_name(&render(&arm.pattern));
                    recv.entry(label).or_default().insert(proc_name.to_owned());
                }
            }
            _ => {}
        }
        for child in stmt.children() {
            collect_msgs(proc_name, child, exchanges, sent, recv, has_msgs);
        }
    }
}

fn extract_msg_name(rendered: &str) -> String {
    let head = rendered.split('(').next().unwrap_or(rendered);
    let head = head.split('{').next().unwrap_or(head);
    head.trim().replace(' ', "")
}
