//! Drift-resistant model-to-Rust binding verification (`binds "src/file.rs::Item";`).

use std::path::{Path, PathBuf};

use crate::ast::Program;
use crate::formal::Finding;

pub fn analyze(module: &str, dg_path: &Path, program: &Program) -> Vec<Finding> {
    let mut findings = Vec::new();
    if program.bindings.is_empty() {
        return findings;
    }

    let root = find_package_root(dg_path);
    for binding in &program.bindings {
        let Some((rel_file, symbol)) = binding.target.split_once("::") else {
            findings.push(Finding::error(
                module,
                "binds",
                Some(binding.line),
                format!(
                    "invalid binding `{}`; expected `path/to/file.rs::Symbol`",
                    binding.target
                ),
            ));
            continue;
        };
        let rs_path = root.join(rel_file);
        let Ok(src) = std::fs::read_to_string(&rs_path) else {
            findings.push(Finding::error(
                module,
                "binds",
                Some(binding.line),
                format!("bound Rust file not found: {}", rs_path.display()),
            ));
            continue;
        };
        let leaf = symbol.rsplit("::").next().unwrap_or(symbol);
        if !contains_item_decl(&src, leaf) {
            findings.push(Finding::error(
                module,
                "binds",
                Some(binding.line),
                format!(
                    "drift detected: `{leaf}` not found in `{rel_file}` (bound by `{}`)",
                    binding.target
                ),
            ));
            continue;
        }
        findings.push(Finding::info(
            module,
            "binds",
            Some(binding.line),
            format!("found a declaration named `{leaf}` in `{rel_file}`. The item path and semantics remain unchecked"),
        ));
    }

    findings
}

/// Look for declaration tokens, excluding comments and string literals.
pub(crate) fn contains_item_decl(src: &str, name: &str) -> bool {
    crate::lexer::lex(src).is_ok_and(|tokens| {
        tokens.windows(2).any(|pair| {
            (pair[0].is("fn") || pair[0].is("struct") || pair[0].is("enum"))
                && pair[1].is_ident()
                && pair[1].is(name)
        })
    })
}

pub(crate) fn find_package_root(dg_path: &Path) -> PathBuf {
    let start = dg_path.parent().unwrap_or_else(|| Path::new("."));
    for dir in start.ancestors() {
        if dir.join("Cargo.toml").is_file() {
            return dir.to_owned();
        }
    }
    start.to_owned()
}
