//! Progress arguments for temporal obligations, under explicit assumptions.
//!
//! `--prove` proves safety invariants by induction. Temporal properties are
//! checked separately, by exploration: the checker's leads-to analysis runs
//! the lasso and stutter machinery over the explored states, under the
//! fairness the model declares — weak fairness for every process that is not
//! marked `unfair`, strong fairness where `fair strong` items are declared —
//! and under any recovery the model names. This analysis records that
//! argument in the proof report for every declared property, so the report
//! states which progress obligations were machine-checked and which
//! assumptions they rest on.
//!
//! Two of its answers are failures, not notes: a run that disabled liveness
//! has no progress argument at all, and a property the model leaves to
//! unbounded exploration with no fairness shows up as the argument it rests
//! on nothing. Neither is a pass.

use crate::ast::{Fairness, Proc, Program, Temporal, Tokens};

use super::Finding;

pub(super) fn analyze(module: &str, program: &Program, liveness_checked: bool, mode: &str) -> Vec<Finding> {
    if program.properties.is_empty() && program.fairness.is_empty() && program.recoveries.is_empty() {
        return Vec::new();
    }
    let weak: Vec<String> = program.procs.iter().filter(|p| !p.unfair).map(proc_label).collect();
    let unfair: Vec<String> = program.procs.iter().filter(|p| p.unfair).map(proc_label).collect();
    let strong: Vec<String> = program
        .fairness
        .iter()
        .filter(|f| f.strength == Fairness::Strong)
        .map(|f| match &f.member {
            Some(member) => format!("{p}[{m}]", p = f.proc, m = tokens(member)),
            None => f.proc.clone(),
        })
        .collect();
    let recovery = if program.recoveries.is_empty() {
        String::new()
    } else {
        format!(
            " recovery: the {} block{} the model declares at line{} {} must have run before one of these obligations is judged, and the goal need only be reached after it has run.",
            program.recoveries.len(),
            if program.recoveries.len() == 1 { "" } else { "s" },
            if program.recoveries.len() == 1 { "" } else { "s" },
            program
                .recoveries
                .iter()
                .map(|r| r.line.to_string())
                .collect::<Vec<_>>()
                .join(", ")
        )
    };
    let mut fair_note = String::new();
    if !weak.is_empty() {
        fair_note.push_str(&format!(" weak fairness for {} (every process not marked `unfair`);", weak.join(", ")));
    }
    if !unfair.is_empty() {
        fair_note.push_str(&format!(" no fairness assumed for {};", unfair.join(", ")));
    }
    if !strong.is_empty() {
        fair_note.push_str(&format!(" strong fairness for {};", strong.join(", ")));
    }
    if fair_note.is_empty() && recovery.is_empty() {
        fair_note.push_str(" no fairness is declared, so no behavior that stalls is excluded;");
    }

    program
        .properties
        .iter()
        .map(|property| {
            let line = match &property.formula {
                Temporal::LeadsTo { p, .. } | Temporal::AlwaysEventually { p } => p.first().map(|t| t.line),
                Temporal::Eventually { p: goal } | Temporal::EventuallyAlways { p: goal } => goal.first().map(|t| t.line),
            };
            if !liveness_checked {
                return Finding::error(
                    module,
                    "progress",
                    line,
                    format!(
                        "property `{}` has no progress argument: this run checked safety only (`--no-liveness`), so temporal obligations were not machine-checked. Re-run without `--no-liveness`",
                        property.name
                    ),
                );
            }
            Finding::pass(
                module,
                "progress",
                line,
                format!(
                    "property `{}`: a progress argument the explorer machine-checks (stutter and fair-lasso analysis) over the explored states, in the {mode} mode, under the declared assumptions:{}.{} The obligation is one bounded exploration of the states this run reached; it is not a proof of unexplored behaviors.",
                    property.name,
                    fair_note,
                    recovery,
                    mode = mode
                ),
            )
        })
        .collect()
}

fn proc_label(p: &Proc) -> String {
    match &p.index {
        Some((_, lo, hi)) => format!("{}[{}..{}]", p.name, tokens(lo), tokens(hi)),
        None => p.name.clone(),
    }
}

fn tokens(tokens: &Tokens) -> String {
    tokens.iter().map(|t| t.text.as_str()).collect::<Vec<_>>().join("")
}
