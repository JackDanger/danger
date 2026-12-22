// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A crate's proofs that its types' values have the facts that they state.

use super::at_each_setting;
use crate::constants::{lent, shapes};
use antt::Term;
use base::ItemId;
use codegen::Unit;
use goals::{Library, Plan, Reach, Uses};
use statements::{Named, list, logic, part_name};
use types::Item;

/// The list of `ProvedLaw`s, before those about first values and statics.
#[never_panics]
pub fn proved(plan: &Plan<'_>, mir: &Unit, depth: usize) -> Term {
    let mut all = Vec::new();
    for it in mir.declarations() {
        if plan.has_facts(it.id())
            && let Some(ty) = plan.items().find(it.id())
        {
            all.push(proved_law(plan.krate(), ty, depth));
        }
    }
    for it in &shapes::all_in(plan, mir) {
        let theorem = Library::Theorems.cite(plan.krate(), &it.name());
        let fields = shapes::law_fields(plan.krate(), it);
        all.push(
            fields
                .with("proof", at_each_setting(theorem, depth))
                .into_record(),
        );
    }
    for it in &lent::all_in(plan, mir) {
        let theorem = Library::Theorems.cite(plan.krate(), &lent::name_of(it));
        let fields = lent::law_fields(plan, it);
        all.push(
            fields
                .with("proof", at_each_setting(theorem, depth))
                .into_record(),
        );
    }
    list(all)
}

/// What the laws about first values and statics assume.
#[never_panics]
pub fn used_for_statics(plan: &Plan<'_>, mir: &Unit) -> Uses {
    let mut uses = Vec::new();
    for it in &shapes::all_in(plan, mir) {
        uses.append(&mut plan.uses_for_first(it));
    }
    for it in &lent::all_in(plan, mir) {
        uses.append(&mut plan.uses_for_lending(it.id()));
    }
    uses
}

/// A declaration's uses, and those laws, which its own crate's functions don't take.
#[never_panics]
pub fn exported_by(plan: &Plan<'_>, id: ItemId) -> Uses {
    let mut uses = plan.uses_of(id, Reach::Partial);
    if let Some(it) = plan.shaped(id) {
        uses.push(it.as_use(plan.krate()));
    }
    if plan.lends(id)
        && let Some(it) = plan.declared(id)
    {
        uses.push(plan.lent_use(it));
    }
    uses
}

#[never_panics]
fn proved_law(krate: &str, ty: &Item, depth: usize) -> Term {
    let (path, stated) = (ty.path(), statements::Library::Contracts);
    let theorem = Library::Theorems.cite(krate, &part_name(path, "facts"));
    Named::new()
        .with("id", Term::project(stated.cite(path, "head"), "id"))
        .with(
            "law",
            logic("facts_law").apply(stated.cite(path, "facts-law")),
        )
        .with(
            "uses",
            Library::Goals.cite(krate, &part_name(path, "facts-uses")),
        )
        .with("proof", at_each_setting(theorem, depth))
        .into_record()
}
