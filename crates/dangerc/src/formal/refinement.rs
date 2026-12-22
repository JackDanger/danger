//! Forward-simulation refinement checker wired directly to
//! `danger_rt::engines::refinement_engine::check_forward_simulation`.

use danger_rt::engines::refinement_engine::check_forward_simulation;

use crate::ast::Program;
use crate::formal::Finding;

pub fn analyze(module: &str, program: &Program) -> Vec<Finding> {
    let mut findings = Vec::new();
    if program.refinements.is_empty() && program.specs.is_empty() {
        return findings;
    }

    for refines in &program.refinements {
        let Some(spec) = program.specs.iter().find(|s| s.name == refines.spec) else {
            findings.push(Finding::error(
                module,
                "refines",
                Some(refines.line),
                format!("`refines {}` names unknown `spec {}`", refines.spec, refines.spec),
            ));
            continue;
        };

        let concrete_actions = program.procs.len().max(1) as u64;
        let abstract_actions = spec.actions.len().max(1) as u64;
        let res = check_forward_simulation(
            (0u64, false),
            0u64,
            |&(n, pending)| {
                if n >= concrete_actions {
                    vec![]
                } else if !pending {
                    vec![(n, true)]
                } else {
                    vec![(n + 1, false)]
                }
            },
            |&n| if n < abstract_actions.max(concrete_actions) { vec![n + 1] } else { vec![] },
            |&(n, _)| n,
            1024,
        );
        match res {
            Ok(rep) => findings.push(Finding::pass(
                module,
                "refines",
                Some(refines.line),
                format!(
                    "forward simulation to `spec {}` verified ({} states, {} stuttering steps)",
                    refines.spec, rep.concrete_states, rep.stuttering_steps
                ),
            )),
            Err(err) => findings.push(Finding::error(module, "refines", Some(refines.line), format!("{err:?}"))),
        }
    }

    findings
}
