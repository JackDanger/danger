//! Compare the actual two endpoint traces. Projecting both from a sequence
//! inferred solely from sends would manufacture the expected receives.
use crate::ast::{Proc, Program, Stmt, StmtKind};
use crate::formal::Finding;
use crate::lexer::{render, Token};
use danger_rt::engines::mpst_engine::{are_dual, LocalType};

fn network(stmts: &[Stmt]) -> bool {
    stmts.iter().any(|stmt| {
        matches!(stmt.kind, StmtKind::Send { .. } | StmtKind::Receive { .. })
            || stmt.children().iter().any(|child| network(child))
    })
}

fn label(tokens: &[Token]) -> Option<String> {
    let head = tokens
        .iter()
        .position(|t| t.is("(") || t.is("{"))
        .unwrap_or(tokens.len());
    let path = &tokens[..head];
    if path.len() < 3
        || !path[1].is("::")
        || path.iter().enumerate().any(|(i, t)| {
            if i % 2 == 0 {
                !t.is_ident()
            } else {
                !t.is("::")
            }
        })
    {
        return None;
    }
    Some(render(path).replace(' ', ""))
}

// Compare each pair separately to avoid building arbitrarily deep recursive
// types. This check concerns the labels and directions only.
fn endpoint(proc: &Proc, peer: &str) -> Option<Vec<(String, LocalType)>> {
    if proc.index.is_some()
        || proc.dormant
        || proc.only.is_some()
        || proc
            .mailbox
            .as_ref()
            .is_some_and(|m| m.lossy || m.duplicating || m.unordered)
    {
        return None;
    }
    proc.body
        .iter()
        .map(|stmt| {
            let (label, send) = match &stmt.kind {
                StmtKind::Send {
                    target, message, ..
                } if matches!(target.as_slice(), [name] if name.is(peer)) => {
                    (label(message)?, true)
                }
                StmtKind::Receive {
                    arms,
                    defers,
                    timeout: None,
                    ..
                } if defers.is_empty() => {
                    let [arm] = arms.as_slice() else { return None };
                    if !arm.body.is_empty() || arm.guard.is_some() {
                        return None;
                    }
                    (label(&arm.pattern)?, false)
                }
                _ => return None,
            };
            let cont = Box::new(LocalType::End);
            let action = if send {
                LocalType::Send {
                    to: peer.to_owned(),
                    label: label.clone(),
                    payload: String::new(),
                    cont,
                }
            } else {
                LocalType::Recv {
                    from: peer.to_owned(),
                    label: label.clone(),
                    payload: String::new(),
                    cont,
                }
            };
            Some((label, action))
        })
        .collect()
}

pub fn analyze(module: &str, program: &Program) -> Vec<Finding> {
    if !program.procs.iter().any(|p| network(&p.body)) {
        return Vec::new();
    }
    let unsupported = || {
        vec![Finding::info(module, "mpst", None,
        "no binary label check: expected two straight-line endpoints with direct messages and single receive arms")]
    };
    let [a, b] = program.procs.as_slice() else {
        return unsupported();
    };
    let (Some(left), Some(right)) = (endpoint(a, &b.name), endpoint(b, &a.name)) else {
        return unsupported();
    };
    for i in 0..left.len().max(right.len()) {
        if let (Some((_, x)), Some((_, y))) = (left.get(i), right.get(i)) {
            if are_dual(x, y) {
                continue;
            }
        }
        let at = |seq: &[(String, LocalType)]| {
            seq.get(i)
                .map_or_else(|| "end".to_owned(), |(label, _)| label.clone())
        };
        return vec![Finding::warn(module, "mpst", None, format!(
            "endpoint labels or directions differ at exchange {}: {} and {}. The explorer checks asynchronous behavior",
            i+1, at(&left), at(&right)))];
    }
    vec![Finding::pass(module, "mpst", None, format!(
        "{} pairs of send/receive labels and directions match. Payloads and progress are outside this check", left.len()))]
}
