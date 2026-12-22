//! Timing, backoff, and constant-time / speculative-execution side-channel checks.

use crate::ast::{Program, Stmt, StmtKind};
use crate::formal::Finding;
use crate::lexer::render;

pub fn analyze(module: &str, program: &Program) -> Vec<Finding> {
    let mut findings = Vec::new();
    let secrets: Vec<&str> = program
        .shared
        .iter()
        .map(|s| s.name.as_str())
        .filter(|n| is_secret_name(n))
        .collect();

    for proc in &program.procs {
        scan_proc(module, &proc.name, &proc.body, &secrets, &mut findings);
    }

    findings
}

fn is_secret_name(name: &str) -> bool {
    let lower = name.to_ascii_lowercase();
    lower.contains("secret") || lower.contains("nonce") || lower.contains("password") || lower.contains("priv_key")
}

fn scan_proc(module: &str, proc_name: &str, stmts: &[Stmt], secrets: &[&str], findings: &mut Vec<Finding>) {
    for stmt in stmts {
        match &stmt.kind {
            StmtKind::Loop { body } => {
                let has_backoff = body.iter().any(|s| {
                    s.source.contains("backoff")
                        || s.source.contains("yield")
                        || s.source.contains("spin_loop")
                });
                let only_cas_spin = body.len() == 1 && render(&[]).is_empty() && {
                    let s = &body[0];
                    s.source.contains("cas ") && s.source.contains("break")
                };
                if only_cas_spin && !has_backoff {
                    findings.push(Finding::info(
                        module,
                        "timing",
                        Some(stmt.line),
                        format!("unbounded CAS spin loop in `{proc_name}` without backoff/yield"),
                    ));
                }
            }
            StmtKind::If { cond, .. } if !secrets.is_empty() => {
                let text = render(cond);
                if let Some(secret) = secrets.iter().find(|s| text.contains(**s)) {
                    findings.push(Finding::warn(
                        module,
                        "const-time",
                        Some(stmt.line),
                        format!("secret-like variable `{secret}` used in branch condition in `{proc_name}` (timing/Spectre hazard)"),
                    ));
                }
            }
            _ => {}
        }
        for child in stmt.children() {
            scan_proc(module, proc_name, child, secrets, findings);
        }
    }
}
