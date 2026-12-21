// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The tactics that the compiler calls. antt checks what they find, so nothing here is trusted.

use antt::{Fields, Term};
use base::Name;
use goals::{Library, Plan, linking};
use types::LangItem;

const HOW_TO_ASK: &str = "to have the default tactic try every goal, put this line in proofs/Lib.antt:
  pub from Rattle.core.specs.Lemmas.Auto use auto as default_tactic
";

/// `first_of (grind_qf, grind default_tactic)`
///
/// If `proofs/` exports no `default_tactic` for the function, antt can't build this call, and so runs
/// no part of it.
#[never_panics]
pub fn default_tactic(krate: &str, function: &str) -> Term {
    let grind = call("grind", vec![nearest_ruleset(krate, function)]);
    call("first_of", vec![call("grind_qf", Vec::new()), grind])
}

/// A crate that doesn't depend on `core` can't import that ruleset.
pub fn how_to_ask(plan: &Plan<'_>) -> Option<&'static str> {
    let items = plan.items();
    let has_core = items.find(items.lang(LangItem::Drop)?)?.krate() == "core";
    has_core.then_some(HOW_TO_ASK)
}

/// For `m-f`, the first that exists of `m-f-default_tactic`, `m-default_tactic` and `default_tactic`.
#[never_panics]
fn nearest_ruleset(krate: &str, function: &str) -> Term {
    let (mut ruleset, mut prefix) = (Library::Proofs.cite(krate, "default_tactic"), String::new());
    for part in function.split('-') {
        prefix = format!("{prefix}{part}-");
        let nearer = Library::Proofs.cite(krate, &format!("{prefix}default_tactic"));
        ruleset = Term::OrElse(Box::new(nearer), Box::new(ruleset));
    }
    ruleset
}

/// Whether `nearest_ruleset` may cite this name of `proofs/`.
#[never_panics]
pub fn is_ruleset(name: &str) -> bool {
    name == "default_tactic" || name.ends_with("-default_tactic")
}

/// It proves a `TypeRule` by going down the type's definition, and stops at any part that doesn't compute.
#[never_panics]
pub fn rule_by_shape(rule: Term) -> Term {
    let mut proof = linking("rule_in_parts").apply(rule);
    for _ in 0..3u32 {
        proof = proof.apply(call("hlevel", vec![linking("by_shape")]));
    }
    proof
}

#[never_panics]
fn call(tactic: &str, mut list: Vec<Term>) -> Term {
    let mut fields = Fields::Empty;
    while let Some(term) = list.pop() {
        fields = Fields::cons("", term, fields);
    }
    Term::Tactic(Name::new(tactic), Box::new(fields))
}
