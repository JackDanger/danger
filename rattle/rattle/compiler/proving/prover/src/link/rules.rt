// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A crate's rules for `Send` and `Sync`. A type with further levels has its rule in its meaning.

use antt::{Module, Term};
use base::ItemPath;
use codegen::Unit;
use goals::{Declared, Plan, linking};
use statements::list;

/// The declarations that have one, at any levels.
#[never_panics]
pub fn with_rules(plan: &Plan<'_>, mir: &Unit) -> Vec<Declared> {
    let mut all = Vec::new();
    for it in mir.declarations() {
        if plan.owes_rule(it.id())
            && let Some(declared) = plan.declared(it.id())
        {
            all.push(declared.clone());
        }
    }
    all
}

#[never_panics]
fn without_levels(plan: &Plan<'_>, mir: &Unit) -> Vec<Declared> {
    let mut all = with_rules(plan, mir);
    all.retain(|it| plan.level_count(it.id()) == 0);
    all
}

/// The list of `TypeRule`s.
#[never_panics]
pub fn stated(plan: &Plan<'_>, mir: &Unit) -> Term {
    let mut all = Vec::new();
    for it in &without_levels(plan, mir) {
        all.extend(plan.declared_rule(it));
    }
    list(all)
}

/// antt limits the steps of each definition, so each proof gets its own.
#[never_panics]
pub fn define_proofs(plan: &Plan<'_>, mir: &Unit, gathered: &mut Module) {
    for it in &without_levels(plan, mir) {
        if !needs_picks(plan, it)
            && let Some(proof) = plan.proved_rule(it)
        {
            gathered.define(&proof_name(it), linking("ProvedRule"), proof, None);
        }
    }
}

/// A closure may hold an opaque type, and a future is one.
#[never_panics]
fn needs_picks(plan: &Plan<'_>, it: &Declared) -> bool {
    plan.is_closure(it.id()) || statements::is_opaque(plan.items(), it.id())
}

/// The list of `ProvedRule`s. One that needs the crate's picks is in place.
#[never_panics]
pub fn proved(plan: &Plan<'_>, library: &ItemPath, mir: &Unit) -> Term {
    let mut all = Vec::new();
    for it in &without_levels(plan, mir) {
        if needs_picks(plan, it) {
            all.extend(plan.proved_rule(it));
        } else {
            all.push(Term::global(library, &proof_name(it)));
        }
    }
    list(all)
}

#[never_panics]
fn proof_name(it: &Declared) -> String {
    format!("{}-threads-proof", it.name())
}
