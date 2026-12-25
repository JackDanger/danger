//! Rely-guarantee contract composition (`requires` / `guarantees`) and
//! `local` vs `assumed` invariant stratification.

use std::collections::HashMap;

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
            severity: Severity::Info,
            line: None,
            message: format!(
                "invariants stratified: {local_count} local, {assumed_count} assumed, {} unspecified",
                program.invariants.len().saturating_sub(local_count + assumed_count)
            ),
            certificate: None,
            subject: None,
        });
    }

    let reqs = program
        .contracts
        .iter()
        .filter(|c| c.kind == ContractKind::Requires)
        .count();
    let guars = program
        .contracts
        .iter()
        .filter(|c| c.kind == ContractKind::Guarantees)
        .count();
    if reqs > 0 || guars > 0 {
        findings.push(Finding {
            module: module.to_owned(),
            analysis: "contracts",
            severity: Severity::Info,
            line: None,
            message: format!("declared {reqs} rely obligation(s) and {guars} guarantee(s)"),
            certificate: None,
            subject: None,
        });
    }

    findings
}

/// Check matching declarations, without claiming that a provider
/// establishes its guarantee or that equal names imply equal predicates.
pub fn analyze_composition(modules: &[(String, Program)]) -> Vec<Finding> {
    let mut findings = Vec::new();
    let mut matched = 0;
    for (module, program) in modules {
        for req in program
            .contracts
            .iter()
            .filter(|c| c.kind == ContractKind::Requires)
        {
            let declared = modules.iter().any(|(provider, candidate)| {
                module != provider
                    && candidate.contracts.iter().any(|g| {
                        g.kind == ContractKind::Guarantees
                            && req.name == g.name
                            && req
                                .expr
                                .iter()
                                .map(|t| &t.text)
                                .eq(g.expr.iter().map(|t| &t.text))
                    })
            });
            if declared {
                matched += 1;
            } else {
                findings.push(Finding::warn(module, "rely-guar", Some(req.line),
                    format!("no other selected module declares `guarantees {}` with the required expression", req.name)));
            }
        }
    }
    if matched > 0 {
        findings.push(Finding::info("<workspace>", "rely-guar", None,
            format!("{matched} cross-module declarations match by name and expression. Implications remain unproved")));
    }
    findings
}
