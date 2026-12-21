//! Rely-guarantee contract composition (`requires` / `guarantees`) and
//! `local` vs `assumed` invariant stratification.

use std::collections::{HashMap, HashSet};

use crate::ast::{ContractKind, InvariantScope, Program};
use crate::formal::{Finding, Severity};

pub fn analyze_module(module: &str, program: &Program) -> Vec<Finding> {
    let mut findings = Vec::new();
    let scopes: HashMap<&str, InvariantScope> = program
        .invariant_scopes
        .iter()
        .map(|(n, s)| (n.as_str(), *s))
        .collect();

    let mut local_count = 0usize;
    let mut assumed_count = 0usize;
    for inv in &program.invariants {
        match scopes.get(inv.name.as_str()).copied() {
            Some(InvariantScope::Local) => local_count += 1,
            Some(InvariantScope::Assumed) => assumed_count += 1,
            None => {}
        }
    }

    if local_count > 0 || assumed_count > 0 {
        findings.push(Finding {
            module: module.to_owned(),
            analysis: "stratify",
            severity: Severity::Pass,
            line: None,
            message: format!(
                "invariants stratified: {local_count} local, {assumed_count} assumed, {} unspecified",
                program.invariants.len().saturating_sub(local_count + assumed_count)
            ),
        });
    }

    let reqs = program.contracts.iter().filter(|c| c.kind == ContractKind::Requires).count();
    let guars = program.contracts.iter().filter(|c| c.kind == ContractKind::Guarantees).count();
    if reqs > 0 || guars > 0 {
        findings.push(Finding {
            module: module.to_owned(),
            analysis: "contracts",
            severity: Severity::Pass,
            line: None,
            message: format!("declared {reqs} rely obligation(s) and {guars} guarantee(s)"),
        });
    }

    findings
}

/// Checks that every `requires NAME` obligation across modules is discharged by some module's
/// `guarantees NAME`.
pub fn analyze_composition(modules: &[(String, Program)]) -> Vec<Finding> {
    let mut findings = Vec::new();
    let mut guaranteed: HashSet<String> = HashSet::new();
    let mut required: Vec<(String, String, u32)> = Vec::new();

    for (name, program) in modules {
        for c in &program.contracts {
            match c.kind {
                ContractKind::Guarantees => {
                    guaranteed.insert(c.name.clone());
                }
                ContractKind::Requires => {
                    required.push((name.clone(), c.name.clone(), c.line));
                }
            }
        }
    }

    if required.is_empty() && guaranteed.is_empty() {
        return findings;
    }

    let mut discharged = 0usize;
    for (module, oblig, line) in required {
        if guaranteed.contains(&oblig) {
            discharged += 1;
        } else {
            findings.push(Finding {
                module,
                analysis: "rely-guar",
                severity: Severity::Warning,
                line: Some(line),
                message: format!(
                    "caller obligation `requires {oblig}` is not discharged by any module's `guarantees {oblig}`"
                ),
            });
        }
    }

    if discharged > 0 {
        findings.push(Finding {
            module: "<workspace>".to_owned(),
            analysis: "rely-guar",
            severity: Severity::Pass,
            line: None,
            message: format!("{discharged} cross-module rely-guarantee obligation(s) matched"),
        });
    }

    findings
}
