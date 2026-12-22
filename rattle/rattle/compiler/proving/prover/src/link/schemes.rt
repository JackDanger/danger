// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a crate proves of its items with further levels, at any levels.

use crate::instances::{Own, Scheme};
use crate::link::rules::with_rules;
use crate::link::{at_picked, described_statics, marker_proof, ranked_proofs};
use crate::select::Selected;
use antt::{Module, Signature, Term};
use base::{ItemId, ItemPath};
use goals::{Asked, Library, Opaque, Plan, at_levels, instances, linking, marker_uses};
use statements::{Named, list, name_of};
use std::collections::BTreeMap;
use types::ItemRef;

#[never_panics]
pub fn define(
    plan: &Plan<'_>,
    selected: &Selected<'_, '_>,
    opaque: &[Opaque],
    generated: &mut Module,
) -> Vec<Scheme> {
    let mut all = BTreeMap::new();
    for it in &selected.functions {
        let (function, id) = (it.function, it.function.id());
        if plan.level_count(id) == 0 {
            continue;
        }

        let (own, mut scheme) = (
            plan.opaque_type_of(id),
            Scheme::new(plan, id, function.name()),
        );
        let proofs = ranked_proofs(plan, it, usize::from(own.is_some()));
        generated.set_signature(plan.signature_of(id));
        for (index, mut proof) in proofs.into_iter().enumerate() {
            if let Some(own) = &own {
                proof = at_picked(plan, own, proof);
            }
            let name = format!("{}-ranked-{index}", function.name());
            let ty = plan.for_any(&plan.opaque_below(id), linking("RankedFunction"));
            generated.define(&name, ty, proof, None);
            scheme.add_proof(&name);
        }
        scheme.ask(function.asked());
        all.insert(id, scheme);
    }

    for it in selected.mir.declarations() {
        if plan.has_meaning(it.id())
            && let Some(ty) = plan.closed().find(it.id())
        {
            let mut scheme = take(plan, it.id(), &name_of(ty.path()), &mut all);
            define_meaning(plan, ty, generated, &mut scheme);
            all.insert(it.id(), scheme);
        }
    }

    // The verdict binds the picks in this order.
    let (mut picked, mut hidden) = (Vec::new(), 0u32);
    for it in opaque {
        let (id, below) = (it.id(), plan.opaque_below(it.id()));
        if plan.level_count(id) == 0 {
            hidden = hidden.saturating_add(1);
            continue;
        }

        let pick = Library::Theorems.cite(plan.krate(), &it.name());
        generated.set_signature(plan.signature_of(id));
        generated.define(
            &shown_name(it),
            plan.for_any(&plan.opaque_below(id), it.hidden()),
            pick,
            None,
        );

        let mut scheme = take(plan, id, &it.name(), &mut all);
        scheme.set_pick(hidden, &shown_name(it));
        for other in below.iter().filter(|other| !other.levels().is_empty()) {
            let (item, levels) = (other.id(), other.levels().to_vec());
            scheme.ask(&[Asked { item, levels }]);
        }
        picked.push(scheme);
    }

    generated.set_signature(Signature::plain());
    picked.extend(all.into_values());
    picked
}

/// A function may share a type's id.
#[never_panics]
fn take(plan: &Plan<'_>, id: ItemId, name: &str, all: &mut BTreeMap<ItemId, Scheme>) -> Scheme {
    all.remove(&id)
        .unwrap_or_else(|| Scheme::new(plan, id, name))
}

#[never_panics]
fn define_meaning(plan: &Plan<'_>, ty: ItemRef<'_>, generated: &mut Module, scheme: &mut Scheme) {
    let id = ty.id();
    let mut uses = vec![list(plan.ownership(id).into_iter().collect())];
    let (mut copies, mut markers) = (Vec::new(), Vec::new());
    if let Some(of_closure) = plan.built_in_markers(id, &[]) {
        uses.push(of_closure);
        markers.push(id);
    }
    for marker in plan.markers_of(id) {
        uses.push(marker_uses(*marker));
        markers.push(marker.id());
    }
    for marker in markers {
        copies.extend(marker_proof(plan, marker, 0));
    }

    uses.extend(plan.rule_uses(id, &[]));
    let mut rules = Vec::new();
    if let Some(declared) = plan.declared(id) {
        rules.extend(plan.proved_rule(declared));
    }

    let joined = |lists| linking("joined").apply(list(lists));
    let meaning = Named::new()
        .with("uses", joined(uses))
        .with("copies", joined(copies))
        .with("rules", list(rules));
    let own: Vec<Opaque> = plan.opaque_type_of(id).into_iter().collect();
    let name = format!("{}-meaning", name_of(ty.path()));
    generated.set_signature(plan.signature_of(id));
    generated.define(
        &name,
        plan.for_any(&own, instances("Meaning")),
        meaning.into_record(),
        None,
    );

    scheme.set_meaning(&name);
    scheme.ask(&plan.asked_beside(id));
}

/// What the crate's other items use with levels, each with the item's name.
#[never_panics]
pub fn asked_by_others(plan: &Plan<'_>, selected: &Selected<'_, '_>) -> Vec<(String, Vec<Asked>)> {
    let mut all = Vec::new();
    for it in &selected.functions {
        if plan.level_count(it.function.id()) == 0 {
            all.push((
                String::from(it.function.name()),
                it.function.asked().to_vec(),
            ));
        }
    }
    for it in described_statics(plan, selected) {
        all.push((String::from(it.name()), plan.asked_beside(it.id())));
    }
    for it in &with_rules(plan, &selected.mir) {
        if plan.level_count(it.id()) == 0 {
            all.push((String::from(it.name()), plan.asked_beside(it.id())));
        }
    }
    all
}

/// The crate's opaque types, with one for each instance of those that have further levels.
#[never_panics]
pub fn each_instance(plan: &Plan<'_>, opaque: &[Opaque], instances: &Own) -> Vec<Opaque> {
    let mut all = Vec::new();
    for it in opaque {
        for instance in instances.of(plan, it.id()) {
            all.push(it.clone().at(instance.levels(plan.level_count(it.id()))));
        }
    }
    all
}

#[never_panics]
pub fn at_shown(library: &ItemPath, opaque: &Opaque, body: Term) -> Term {
    let shown = Term::global(library, &shown_name(opaque));
    Term::LetInstance(Box::new(at_levels(shown, opaque.levels())), Box::new(body))
}

#[never_panics]
fn shown_name(opaque: &Opaque) -> String {
    format!("{}-shown", opaque.name())
}
