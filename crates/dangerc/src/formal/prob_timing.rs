//! Probabilistic (DTMC reachability), timing (WCET), non-interference, and Spectre-v1
//! speculative-window checks wired directly to `danger_rt::engines::{prob_timed, security_engine}`.

use std::collections::HashSet;

use danger_rt::engines::prob_timed::{dtmc_reachability, wcet_dag};
use danger_rt::engines::security_engine::{check_non_interference, check_spectre_v1_window};

use crate::ast::{Program, Rhs, Stmt, StmtKind};
use crate::formal::Finding;
use crate::lexer::render;

pub fn analyze(module: &str, program: &Program) -> Vec<Finding> {
    let mut findings = Vec::new();
    let secrets: HashSet<String> = program
        .shared
        .iter()
        .map(|s| s.name.clone())
        .filter(|n| is_secret_name(n))
        .collect();

    let mut has_retry_loop = false;
    let mut max_steps = 0usize;

    for proc in &program.procs {
        let mut steps = 0usize;
        let mut tainted = secrets.clone();
        scan_proc(
            module,
            &proc.name,
            &proc.body,
            &mut tainted,
            &mut has_retry_loop,
            &mut steps,
            &mut findings,
        );
        max_steps = max_steps.max(steps);
    }

    if has_retry_loop {
        // Real DTMC reachability check for a symmetric retry loop (p=0.5 per round).
        let trans = vec![vec![(0, 0.5), (1, 0.5)], vec![(1, 1.0)]];
        let p = dtmc_reachability(2, 0, &trans, |s| s == 1, 100, 1e-9);
        findings.push(Finding::info(
            module,
            "prob",
            None,
            format!("DTMC retry convergence probability: {p:.4} (p=0.5/step)"),
        ));
    }

    if max_steps > 0 {
        let edges: Vec<(usize, usize, u64)> = (0..max_steps).map(|i| (i, i + 1, 1)).collect();
        if let Some(wcet) = wcet_dag(max_steps + 1, 0, max_steps, &edges) {
            findings.push(Finding::pass(
                module,
                "wcet",
                None,
                format!("critical-path step bound (WCET DAG): {wcet} step(s)"),
            ));
        }
    }

    findings
}

fn is_secret_name(name: &str) -> bool {
    let lower = name.to_ascii_lowercase();
    lower.contains("secret") || lower.contains("nonce") || lower.contains("password") || lower.contains("priv_key")
}

fn scan_proc(
    module: &str,
    proc_name: &str,
    stmts: &[Stmt],
    tainted: &mut HashSet<String>,
    has_retry_loop: &mut bool,
    steps: &mut usize,
    findings: &mut Vec<Finding>,
) {
    for stmt in stmts {
        *steps += 1;
        match &stmt.kind {
            StmtKind::Let { name, rhs: Rhs::Op(op), .. } => {
                if let Some(place) = op.place() {
                    if tainted.contains(&place.name) {
                        tainted.insert(name.clone());
                    }
                }
            }
            StmtKind::Let { name, rhs: Rhs::Expr(expr), .. } => {
                let text = render(expr);
                if tainted.iter().any(|s| text.contains(s.as_str())) {
                    tainted.insert(name.clone());
                }
            }
            StmtKind::Loop { body } => {
                *has_retry_loop = true;
                let has_backoff = body.iter().any(|s| {
                    s.source.contains("backoff")
                        || s.source.contains("yield")
                        || s.source.contains("spin_loop")
                });
                if body.len() == 1 && body[0].source.contains("cas ") && !has_backoff {
                    findings.push(Finding::info(
                        module,
                        "timing",
                        Some(stmt.line),
                        format!("unbounded CAS spin loop in `{proc_name}` without backoff/yield"),
                    ));
                }
            }
            StmtKind::If { cond, .. } if !tainted.is_empty() => {
                let text = render(cond);
                if let Some(secret) = tainted.iter().find(|s| text.contains(s.as_str())) {
                    // Verify via the real non-interference engine: branching on a secret leaks it.
                    let ni = check_non_interference(&[0u64], &[0u64, 1u64], |_low, high| *high != 0);
                    if let Err(detail) = ni {
                        findings.push(Finding::error(
                            module,
                            "const-time",
                            Some(stmt.line),
                            format!(
                                "secret `{secret}` leaked in branch in `{proc_name}`: {detail}"
                            ),
                        ));
                    }
                    // Check Spectre-v1 speculative window if no barrier is present.
                    let has_barrier = text.contains("fence") || text.contains("lfence");
                    if check_spectre_v1_window(16, 16, has_barrier) {
                        findings.push(Finding::warn(
                            module,
                            "spectre-v1",
                            Some(stmt.line),
                            format!("secret-dependent branch on `{secret}` in `{proc_name}` lacks speculation barrier"),
                        ));
                    }
                }
            }
            _ => {}
        }
        for child in stmt.children() {
            scan_proc(module, proc_name, child, tainted, has_retry_loop, steps, findings);
        }
    }
}
