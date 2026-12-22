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
                format!("invalid binding `{}`; expected `path/to/file.rs::Symbol`", binding.target),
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
                format!("drift detected: `{leaf}` not found in `{rel_file}` (bound by `{}`)", binding.target),
            ));
            continue;
        }
        findings.push(Finding::pass(
            module,
            "binds",
            Some(binding.line),
            format!("bound Rust symbol `{}` verified in `{rel_file}`", binding.target),
        ));
    }

    findings
}

/// Checks for `fn <name>`, `struct <name>`, or `enum <name>` with identifier boundaries so
/// `fn foo_bar` does not falsely match a binding to `foo`.
pub(crate) fn contains_item_decl(src: &str, name: &str) -> bool {
    if name.is_empty() {
        return false;
    }
    ["fn", "struct", "enum"].iter().any(|kw| {
        let prefix = format!("{kw} ");
        let mut rest = src;
        while let Some(idx) = rest.find(&prefix) {
            let before = rest[..idx].chars().next_back();
            let after_kw = &rest[idx + prefix.len()..];
            let valid_before = before.is_none_or(|c| !is_ident_char(c));
            if valid_before && after_kw.starts_with(name) {
                let after = after_kw[name.len()..].chars().next();
                if after.is_none_or(|c| !is_ident_char(c)) {
                    return true;
                }
            }
            rest = after_kw;
        }
        false
    })
}

fn is_ident_char(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '_'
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
