//! Translation validation wired directly to `danger_rt::engines::tv_engine::validate_bv_equiv`
//! (Z3 `QF_BV`) plus atomic `Ordering::*` strength checks against bound Rust files.

use std::collections::HashSet;
use std::path::Path;

use danger_rt::engines::smt_induction::SmtResult;
use danger_rt::engines::tv_engine::validate_bv_equiv;

use crate::ast::{Ordering, Program};
use crate::formal::bind::find_package_root;
use crate::formal::weak_mem::collect_events;
use crate::formal::Finding;
use crate::lexer::render;

pub fn analyze(module: &str, dg_path: &Path, program: &Program, prove: bool) -> Vec<Finding> {
    let mut findings = Vec::new();

    // Check `#[tv]` / `equiv(lhs, rhs)` style `guarantees` contracts using Z3 QF_BV when `--prove`.
    if prove {
        for c in &program.contracts {
            if c.name.starts_with("tv_") {
                let text = render(&c.expr);
                if let Some((lhs, rhs)) = text.split_once("==") {
                    let (lhs, rhs) = (lhs.trim(), rhs.trim());
                    let smt_lhs = to_bv_smt(lhs);
                    let smt_rhs = to_bv_smt(rhs);
                    if let (Some(l), Some(r)) = (smt_lhs, smt_rhs) {
                        match validate_bv_equiv(64, &["x"], &l, &r) {
                            SmtResult::Proved => {
                                findings.push(Finding::pass(
                                    module,
                                    "trans-val",
                                    Some(c.line),
                                    format!("BV equivalence `{}` proved via Z3 QF_BV", c.name),
                                ));
                            }
                            SmtResult::Counterexample(_) => {
                                findings.push(Finding::error(
                                    module,
                                    "trans-val",
                                    Some(c.line),
                                    format!("BV equivalence `{}` DISPROVED via Z3 QF_BV: `{lhs}` != `{rhs}`", c.name),
                                ));
                            }
                            SmtResult::Unavailable => {}
                        }
                    }
                }
            }
        }
    }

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
                        "`{rel_file}` uses extra ordering(s) [{}] not declared in `{module}`",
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

fn to_bv_smt(expr: &str) -> Option<String> {
    let parts: Vec<&str> = expr.split_whitespace().collect();
    if parts.len() == 3 && parts[0] == "x" {
        let n = parts[2].parse::<u64>().ok()?;
        let op = match parts[1] {
            "*" => "bvmul",
            "<<" => "bvshl",
            ">>" => "bvlshr",
            "+" => "bvadd",
            "-" => "bvsub",
            "&" => "bvand",
            "|" => "bvor",
            "^" => "bvxor",
            _ => return None,
        };
        return Some(format!("({op} x (_ bv{n} 64))"));
    }
    None
}

fn rank(o: Ordering) -> u8 {
    match o {
        Ordering::Relaxed => 0,
        Ordering::Acquire | Ordering::Release => 1,
        Ordering::AcqRel => 2,
        Ordering::SeqCst => 3,
    }
}
