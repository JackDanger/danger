// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The declarations that an author can paste, to begin a function's proof.

use crate::generated::marks::WrittenMarks;
use crate::hiding::Hiding;
use crate::theorem::hidden_errors::taken_by;
use base::ItemId;
use goals::{Plan, Planned};
use proof_terms::{Proof, Unpromised};
use statements::Terms;
use types::ItemRef;

const UNFOLDING: &str =
    "  -- A tactic sees inside an `unfoldable` spec only with the line `unfolding NAME` here.\n";

#[derive(Drop)]
pub struct Skeleton {
    id: ItemId,
    function: String,
    /// These four are a [`Proof`]'s.
    parameters: Vec<&'static str>,
    ungiven: Vec<String>,
    gives_claims: bool,
    unpromised: Vec<Unpromised>,
}

impl Skeleton {
    #[never_panics]
    pub fn of(function: &Planned, proof: &Proof) -> Self {
        Skeleton {
            id: function.id(),
            function: String::from(function.name()),
            parameters: proof.parameters.clone(),
            ungiven: proof.ungiven.clone(),
            gives_claims: proof.gives_claims,
            unpromised: proof.unpromised.clone(),
        }
    }

    pub fn unpromised(&self, goal: &str) -> Option<&Unpromised> {
        self.unpromised.iter().find(|it| it.goal == goal)
    }

    pub fn marks(&self, plan: &Plan<'_>, marks: &WrittenMarks, goals: &[&Unpromised]) -> String {
        match binder_of_levels(plan, self.id) {
            Some(marked) if !goals.is_empty() => marks.advice(plan, marked.get(), goals),
            _ => String::new(),
        }
    }

    /// It is empty unless `Invariants.antt` could give the function something, and doesn't.
    #[never_panics]
    pub fn given(&self, plan: &Plan<'_>, hiding: &Hiding) -> String {
        if self.ungiven.is_empty() {
            return String::new();
        }

        let name = self.function.as_str();
        let cited = format!("{name}-given");
        let (imports, mut binders) = citing(plan, hiding, "invariants", "given", &cited);
        for parameter in &self.parameters {
            binders.push_str(&format!("({parameter} : _) → "));
        }
        let bound = levels_of(plan, self.id, " ");
        let mut levels = levels_of(plan, self.id, ", ");
        if self.gives_claims {
            levels.push_str(", _");
        }

        let (passed, mut fields) = (self.passed(), String::new());
        for field in &self.ungiven {
            fields.push_str(&format!(" {field} = ..;"));
        }
        let mut text = format!("give those in proofs/Invariants.antt, like this:\n{imports}");
        text.push_str(
            &format!("  abbrev pub {name} {{{bound}}} : {binders}{name}-given {{{levels}}}{passed}\n"),
        );
        text.push_str(&format!("  {name}{passed} = record {{{fields} }}\n"));
        text
    }

    #[never_panics]
    pub fn answer(&self, plan: &Plan<'_>, hiding: &Hiding, goal: &str, has_record: bool) -> String {
        let name = format!("{}-{goal}", self.function);
        let (imports, binders) = citing(plan, hiding, "proofs", "needs", &format!("{name}-goal"));
        let bound = levels_of(plan, self.id, " ");
        let levels = levels_of(plan, self.id, ", ");
        let (passed, known) = (self.passed(), if has_record { " known" } else { "" });

        let mut text = imports;
        text.push_str(&format!("  pub {name} {{{bound}}} : {binders}{name}-goal {{{levels}}}\n"));
        text.push_str(&format!("{UNFOLDING}  {name}{passed}{known} = grind_qf\n"));
        text
    }

    #[never_panics]
    fn passed(&self) -> String {
        let mut text = String::new();
        for parameter in &self.parameters {
            text.push_str(&format!(" {parameter}"));
        }
        text
    }
}

/// It proves `X-is_parametric` if the invariant is about the lengths of lists.
#[never_panics]
pub fn is_parametric(plan: &Plan<'_>, hiding: &Hiding, name: &str) -> String {
    let (imports, binders) = citing(plan, hiding, "invariants", "given", &format!("{name}-goal"));
    let mut text = format!("prove it in proofs/Invariants.antt, like this:\n{imports}");
    text.push_str("  from native.List use length-map\n");
    text.push_str(&format!("  pub {name} {{𝓁}} : {binders}{name}-goal {{𝓁}}\n"));
    text.push_str(&format!("  {name} = grind length-map\n"));
    text
}

/// What the module `own` starts with to have the target.
#[never_panics]
pub fn header_of(own: &str) -> String {
    let import = "  from RattleGenerated.Prelude use ThisTarget\n";
    format!("{import}  mod {own} ⦃this_target : ThisTarget⦄ where\n")
}

/// What the module `own` starts with to cite this definition, and the instances that a citer takes.
#[never_panics]
fn citing(
    plan: &Plan<'_>,
    hiding: &Hiding,
    own: &str,
    library: &str,
    cited: &str,
) -> (String, String) {
    let mut imports = header_of(own);
    imports.push_str(&format!("  from Rattle.{}.crate.{library} use {cited}\n", plan.krate()));
    let mut binders = String::new();
    for (krate, part) in &taken_by(plan, hiding, cited) {
        imports.push_str(&format!("  from Rattle.{krate}.contracts use {part}-Hidden\n"));
        binders.push_str(&format!("⦃the-{part} : {part}-Hidden {{𝓁}}⦄ → "));
    }
    (imports, binders)
}

#[never_panics]
pub fn levels_of(plan: &Plan<'_>, function: ItemId, between: &str) -> String {
    let mut text = String::new();
    if let Some(item) = binder_of_levels(plan, function) {
        for level in item.get().generics().levels() {
            text.push_str(&format!("{}{between}", level.name().as_str()));
        }
    }
    text.push_str("𝓁");
    text
}

/// A closure has its maker's.
#[never_panics]
fn binder_of_levels<'a>(plan: &Plan<'a>, function: ItemId) -> Option<ItemRef<'a>> {
    let own = plan.closed().find(function)?;
    match Terms::new(own).ok()?.scope.enclosing() {
        Some(maker) => Some(maker.item()),
        None => Some(own),
    }
}
