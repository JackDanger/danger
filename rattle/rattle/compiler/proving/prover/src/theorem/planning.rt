// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Lists what the crate's functions and declarations use, from which their goals are chosen.

use crate::closures::inferring::BodyLevels;
use crate::code::{antt_name, define_declaration, name_in_contracts, own_declaration};
use crate::constants::shapes;
use crate::headers::Headers;
use crate::{Contracts, Crate, Error};
use antt::Module;
use base::Name;
use codegen::Unit;
use elaborate::Elaborated;
use goals::{Declared, Library, Plan};
use mir::Declaration;
use std::collections::BTreeMap;
use types::ClosedItems;

/// Also defines the declarations that the crate's contracts don't have.
#[never_panics]
pub(super) fn plan_crate<'a>(
    headers: &'a Headers,
    items: ClosedItems<'a>,
    type_depth: u32,
    source: &Crate<'_>,
    whole: &Unit,
    bodies: &[Elaborated],
    leveled: &[BodyLevels],
    contracts: &[Contracts],
    in_invariants: &[String],
    src: &mut Module,
) -> Result<Plan<'a>, Vec<Error>> {
    let mut plan = Plan::new(
        headers.definitions.krate(),
        type_depth,
        items,
        &headers.summaries,
        &headers.unstated,
    )
    .map_err(|item| vec![Error::MissingContract(Name::new(item.path().as_str()))])?;

    plan.knows_word_size = crate::target::are_listed(source);
    shapes::prepare(&mut plan, &source.computed, contracts);
    crate::constants::tables::add_held(&mut plan);
    plan.in_invariants.extend(in_invariants.to_vec());
    for below in contracts {
        plan.has_access |= below.krate() == "access";
        for it in below.declarations().declarations() {
            let declared = || Declared::new(
                it.id(),
                below.krate(),
                Library::Mir,
                antt_name(it.name()),
            );

            // Its own are below, but for those of the constants that each use builds.
            if matches!(it.item().get(), Declaration::Static(_)) && below.krate() != plan.krate() {
                plan.make_read_only(declared(), it.item());
            }
            plan.add_declaration(declared(), it.item());
        }
    }

    plan.private_constants = headers.private_constants.clone();
    plan.valued = headers.valued.items.clone();
    plan.in_tables = headers.valued.in_tables.clone();
    for it in whole.declarations() {
        if headers.valued.read_only.contains(&it.id())
            || !in_invariants.contains(&antt_name(it.name()))
        {
            plan.make_read_only(own_declaration(plan.krate(), contracts, it), it.item());
        }
        if !in_invariants.contains(&antt_name(it.name())) {
            plan.give_default_item(it.id());
        }
        if plan.is_too_large(it.id()) {
            continue;
        }

        if name_in_contracts(plan.krate(), contracts, it).is_none() {
            define_declaration(src, it);
            plan.add_declaration(own_declaration(plan.krate(), contracts, it), it.item());
        }
    }
    crate::constants::lent::check_owed(&plan, headers)?;

    let mut tables = BTreeMap::new();
    for (elaborated, levels) in bodies.iter().zip(leveled.iter()) {
        for (id, body) in elaborated.bodies() {
            let table = body.function().table();
            tables.insert(items.get().in_mir(*id), (table, levels.asked_by(*id)));
            for method in proof_terms::future_methods(items.get(), *id) {
                tables.insert(method, (table, levels.asked_by(*id)));
            }
        }
    }
    for it in whole.functions() {
        if !plan
            .items()
            .find(it.id())
            .is_some_and(|item| item.is_foreign_function())
        {
            let (table, asked) = match tables.remove(&it.id()) {
                Some((table, asked)) => (Some(table), asked),
                None => (None, Vec::new()),
            };
            plan.add_function(
                it.id(),
                &antt_name(it.name()),
                Some(it.item()),
                table,
                asked,
            );
        }
    }
    for (id, (table, asked)) in tables {
        if items.get().shared_default(id).is_some()
            && let Some(item) = items.find(id)
        {
            plan.add_function(
                id,
                &statements::name_of(item.path()),
                None,
                Some(table),
                asked,
            );
        }
    }
    plan.finish();
    Ok(plan)
}
