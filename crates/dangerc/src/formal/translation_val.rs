//! Translation validation wired directly to `danger_rt::engines::tv_engine::validate_bv_equiv`
//! (Z3 `QF_BV`) plus a file-wide inventory of `Ordering::*` mentions.

use std::collections::HashSet;
use std::path::Path;

use danger_rt::engines::smt_induction::SmtResult;
use danger_rt::engines::tv_engine::validate_bv_equiv;

use crate::ast::{Contract, ContractKind, Ordering, Program};
use crate::formal::bind::find_package_root;
use crate::formal::weak_mem::collect_orders;
use crate::formal::Finding;
use crate::lexer::Token;

/// A tv_ guarantee is an independent, universally quantified bit-vector
/// identity. It cannot act as an assumption for invariant induction.
pub fn discharge<'a>(
    module: &str,
    program: &'a Program,
    findings: &mut Vec<Finding>,
) -> std::borrow::Cow<'a, Program> {
    let mut remaining = std::borrow::Cow::Borrowed(program);
    if program.contracts.iter().any(|c| c.name.starts_with("tv_")) {
        remaining.to_mut().contracts.retain(|contract| {
            if !contract.name.starts_with("tv_") {
                return true;
            }
            let result = check_contract(module, contract);
            let proved = result.severity == super::Severity::Pass;
            findings.push(result);
            !proved
        });
    }
    remaining
}

fn check_contract(module: &str, c: &Contract) -> Finding {
    let name = &c.name;
    let line = Some(c.line);
    let unsupported = || {
        Finding::error(module, "trans-val", line,
        format!("unsupported 64-bit identity `{name}`: expected `guarantees tv_NAME: x OP N == x OP N;`"))
    };
    let [a, b, n, equal, d, e, m] = c.expr.as_slice() else {
        return unsupported();
    };
    if c.kind != ContractKind::Guarantees || !equal.is("==") {
        return unsupported();
    }
    let (Some(lhs), Some(rhs)) = (term(a, b, n), term(d, e, m)) else {
        return unsupported();
    };
    let _ = super::z3::prepare();
    match validate_bv_equiv(64, &["x"], &lhs, &rhs) {
        SmtResult::Proved => Finding::pass(
            module,
            "trans-val",
            line,
            format!("64-bit wrapping identity `{name}` proved via Z3 QF_BV"),
        ),
        SmtResult::Counterexample(_) => Finding::error(
            module,
            "trans-val",
            line,
            format!("64-bit wrapping identity `{name}` DISPROVED via Z3 QF_BV"),
        ),
        SmtResult::Unavailable => Finding::error(
            module,
            "trans-val",
            line,
            format!("Z3 could not establish the QF_BV identity `{name}`"),
        ),
    }
}

fn term(var: &Token, op: &Token, value: &Token) -> Option<String> {
    if !var.is("x") {
        return None;
    }
    let n = super::scalar::literal("u64", std::slice::from_ref(value))?;
    let op = match op.text.as_str() {
        "*" => "bvmul",
        "<<" if n < 64 => "bvshl",
        ">>" if n < 64 => "bvlshr",
        "+" => "bvadd",
        "-" => "bvsub",
        "&" => "bvand",
        "|" => "bvor",
        "^" => "bvxor",
        _ => return None,
    };
    Some(format!("({op} x (_ bv{n} 64))"))
}

pub fn analyze(module: &str, dg_path: &Path, program: &Program) -> Vec<Finding> {
    let mut findings = Vec::new();
    if program.bindings.is_empty() {
        return findings;
    }

    let mut model_orders: HashSet<Ordering> = HashSet::new();
    for proc in &program.procs {
        collect_orders(&proc.body, &mut model_orders);
    }
    if model_orders.is_empty() {
        return findings;
    }

    let root = find_package_root(dg_path);
    for binding in &program.bindings {
        let Some((rel_file, _)) = binding.target.split_once("::") else {
            continue;
        };
        let Ok(src) = std::fs::read_to_string(root.join(rel_file)) else {
            continue;
        };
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
        let extra = rust_orders
            .iter()
            .filter(|o| !model_orders.contains(o))
            .map(|o| o.word())
            .collect::<Vec<_>>();
        if !extra.is_empty() {
            findings.push(Finding::info(module, "trans-val", Some(binding.line), format!(
                "`{rel_file}` mentions extra ordering(s) [{}]. File-wide names cannot verify a lowering",
                extra.join(", ")
            )));
        }
    }
    findings
}
