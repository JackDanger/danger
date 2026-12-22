//! Translation validation (Alive2-style) checking that `.dg` atomic memory orderings are at
//! least as strong as—and agree with—the `Ordering::*` tokens in bound `.rs` files.

use std::collections::HashSet;
use std::path::Path;

use crate::ast::{Ordering, Program};
use crate::formal::bind::find_package_root;
use crate::formal::weak_mem::collect_events;
use crate::formal::Finding;

pub fn analyze(module: &str, dg_path: &Path, program: &Program) -> Vec<Finding> {
    let mut findings = Vec::new();
    if program.bindings.is_empty() {
        return findings;
    }

    let mut model_orders: HashSet<Ordering> = HashSet::new();
    for proc in &program.procs {
        let mut events = Vec::new();
        collect_events(&proc.name, &proc.body, &mut events);
        for ev in events {
            model_orders.insert(ev.ordering);
        }
    }
    if model_orders.is_empty() {
        return findings;
    }
    let min_model_rank = model_orders.iter().map(|o| rank(*o)).min().unwrap_or(0);

    let root = find_package_root(dg_path);
    for binding in &program.bindings {
        let Some((rel_file, _)) = binding.target.split_once("::") else { continue };
        let Ok(src) = std::fs::read_to_string(root.join(rel_file)) else { continue };
        let mut rust_orders: Vec<Ordering> = Vec::new();
        for (tok, ord) in [
            ("Relaxed", Ordering::Relaxed),
            ("Acquire", Ordering::Acquire),
            ("Release", Ordering::Release),
            ("AcqRel", Ordering::AcqRel),
            ("SeqCst", Ordering::SeqCst),
        ] {
            if src.contains(&format!("Ordering::{tok}")) {
                rust_orders.push(ord);
            }
        }
        if rust_orders.is_empty() {
            continue;
        }
        let weaker: Vec<&str> = rust_orders
            .iter()
            .filter(|o| rank(**o) < min_model_rank)
            .map(|o| o.word())
            .collect();
        if !weaker.is_empty() {
            findings.push(Finding::error(
                module,
                "trans-val",
                Some(binding.line),
                format!(
                    "unsound lowering in `{rel_file}`: Rust uses weaker ordering(s) [{}] than `{module}` minimum",
                    weaker.join(", ")
                ),
            ));
        } else {
            let unmodeled: Vec<&str> = rust_orders
                .iter()
                .filter(|o| !model_orders.contains(o))
                .map(|o| o.word())
                .collect();
            if !unmodeled.is_empty() {
                findings.push(Finding::info(
                    module,
                    "trans-val",
                    Some(binding.line),
                    format!(
                        "`{rel_file}` uses stronger/extra ordering(s) [{}] not declared in `{module}` (potential weakening opportunity)",
                        unmodeled.join(", ")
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
    }

    findings
}

fn rank(o: Ordering) -> u8 {
    match o {
        Ordering::Relaxed => 0,
        Ordering::Acquire | Ordering::Release => 1,
        Ordering::AcqRel => 2,
        Ordering::SeqCst => 3,
    }
}
