//! Translation validation (Alive2-style) checking that `.dg` atomic memory orderings agree
//! with the Rust `Ordering::*` tokens in bound `.rs` files.

use std::collections::HashSet;
use std::path::Path;

use crate::ast::Program;
use crate::formal::bind::find_package_root;
use crate::formal::weak_mem::collect_events;
use crate::formal::Finding;

pub fn analyze(module: &str, dg_path: &Path, program: &Program) -> Vec<Finding> {
    let mut findings = Vec::new();
    if program.bindings.is_empty() {
        return findings;
    }

    let mut model_orders: HashSet<&'static str> = HashSet::new();
    for proc in &program.procs {
        let mut events = Vec::new();
        collect_events(&proc.name, &proc.body, &mut events);
        for ev in events {
            model_orders.insert(rust_order_name(ev.ordering));
        }
    }
    if model_orders.is_empty() {
        return findings;
    }

    let root = find_package_root(dg_path);
    for binding in &program.bindings {
        let Some((rel_file, _)) = binding.target.split_once("::") else { continue };
        let Ok(src) = std::fs::read_to_string(root.join(rel_file)) else { continue };
        let mut rust_orders: HashSet<&str> = HashSet::new();
        for ord in ["Relaxed", "Acquire", "Release", "AcqRel", "SeqCst"] {
            if src.contains(&format!("Ordering::{ord}")) {
                rust_orders.insert(ord);
            }
        }
        if rust_orders.is_empty() {
            continue;
        }
        let missing: Vec<&&str> = rust_orders
            .iter()
            .filter(|o| !model_orders.contains(**o))
            .collect();
        if !missing.is_empty() {
            let names: Vec<&str> = missing.into_iter().map(|s| *s).collect();
            findings.push(Finding::info(
                module,
                "trans-val",
                Some(binding.line),
                format!(
                    "bound `{rel_file}` uses Ordering::[{}] not modeled in `{module}`",
                    names.join(", ")
                ),
            ));
        } else {
            findings.push(Finding::pass(
                module,
                "trans-val",
                Some(binding.line),
                format!("atomic orderings in `{rel_file}` match `{module}`"),
            ));
        }
    }

    findings
}

fn rust_order_name(o: crate::ast::Ordering) -> &'static str {
    match o {
        crate::ast::Ordering::Relaxed => "Relaxed",
        crate::ast::Ordering::Acquire => "Acquire",
        crate::ast::Ordering::Release => "Release",
        crate::ast::Ordering::AcqRel => "AcqRel",
        crate::ast::Ordering::SeqCst => "SeqCst",
    }
}
