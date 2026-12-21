//! Drift-resistant model-to-Rust binding verification (`binds "src/file.rs::Item";`).

use std::path::Path;

use crate::ast::Program;
use crate::formal::{Finding, Severity};

pub fn analyze(module: &str, dg_path: &Path, program: &Program) -> Vec<Finding> {
    let mut findings = Vec::new();
    if program.bindings.is_empty() {
        return findings;
    }

    let root = find_package_root(dg_path);
    for binding in &program.bindings {
        let Some((rel_file, symbol)) = binding.target.split_once("::") else {
            findings.push(Finding {
                module: module.to_owned(),
                analysis: "binds",
                severity: Severity::Error,
                line: Some(binding.line),
                message: format!(
                    "invalid binding `{}`; expected `path/to/file.rs::Symbol`",
                    binding.target
                ),
            });
            continue;
        };
        let rs_path = root.join(rel_file);
        let Ok(src) = std::fs::read_to_string(&rs_path) else {
            findings.push(Finding {
                module: module.to_owned(),
                analysis: "binds",
                severity: Severity::Error,
                line: Some(binding.line),
                message: format!("bound Rust file not found: {}", rs_path.display()),
            });
            continue;
        };
        let leaf = symbol.rsplit("::").next().unwrap_or(symbol);
        let found = src.contains(&format!("fn {leaf}"))
            || src.contains(&format!("struct {leaf}"))
            || src.contains(&format!("enum {leaf}"));
        if !found {
            findings.push(Finding {
                module: module.to_owned(),
                analysis: "binds",
                severity: Severity::Error,
                line: Some(binding.line),
                message: format!(
                    "drift detected: `{leaf}` not found in `{rel_file}` (bound by `{}`)",
                    binding.target
                ),
            });
            continue;
        }
        findings.push(Finding {
            module: module.to_owned(),
            analysis: "binds",
            severity: Severity::Pass,
            line: Some(binding.line),
            message: format!("bound Rust symbol `{}` verified in `{rel_file}`", binding.target),
        });
    }

    findings
}

fn find_package_root(dg_path: &Path) -> std::path::PathBuf {
    let start = dg_path.parent().unwrap_or_else(|| Path::new("."));
    for dir in start.ancestors() {
        if dir.join("Cargo.toml").is_file() {
            return dir.to_owned();
        }
    }
    start.to_owned()
}
