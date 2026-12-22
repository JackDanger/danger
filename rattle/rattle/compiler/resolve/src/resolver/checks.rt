// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The errors that show only once every header has resolved.

mod cycles;

ghost { from Rattle.resolve.specs.Presence use AreLocated };
ghost { from Rattle.types.specs.Closure.Closed use HasTraits, IsClosed };
ghost { from Rattle.types.specs.Known use IsIn };

use super::privacy::check_privacy;
use super::rings::changes_levels;
use crate::collect::{Declared, Kind};
use crate::names::imports::Glob;
use crate::resolver::Place;
use crate::{Definitions, Diagnostic, Error, ImplError, LevelError, headers};
use base::ItemId;
use parallel::{cheap_cuts, concat, unzip};
use pool::Pool;
use std::collections::HashMap;
use syntax::ItemKind;
use types::proved::Inference;
use types::{Head, Item, Items};

pub(super) fn check_items(
    pool: &Pool,
    definitions: &Definitions,
    locations: &[Place<'_>],
) -> Vec<Diagnostic>
    requires { IsClosed definitions.now.items × AreLocated definitions.now.items locations.now }
{
    let (repeated, constants) = unzip(pool.map(
        &cheap_cuts(pool, locations.len()),
        |cut|
            requires {
                (cut.now.end ≤ length locations.now)
                × IsClosed definitions.now.items
                × AreLocated definitions.now.items locations.now
            }
        { check_each(definitions, locations, *cut) },
    ));
    let errors = concat(repeated);
    if errors.is_empty() {
        cyclic_constants(definitions, &concat(constants))
    } else {
        errors
    }
}

/// Also gives the computed constants.
fn check_each<'s>(
    definitions: &Definitions,
    locations: &[Place<'s>],
    cut: parallel::Cut,
) -> (Vec<Diagnostic>, Vec<Place<'s>>)
    requires located {
        IsClosed definitions.now.items × AreLocated definitions.now.items locations.now
    }
    requires cut { cut.end ≤ length locations.now }
{
    let (mut errors, mut constants) = (Vec::new(), Vec::new());
    for index in cut.start()..cut.end() {
        let location = &locations[index];
        let item = definitions.items().present(location.id);
        if let Err(error) = check_privacy(definitions, item).and(check_levels(definitions, item)) {
            errors.push(diagnostic(location, error));
            continue;
        }
        check_members(definitions, locations, item, &mut errors);
        if is_computed_constant(item) {
            constants.push(Place {
                id: location.id,
                module: location.module,
                file: location.file,
                item: location.item,
                origin: location.origin,
            });
        }
    }
    (errors, constants)
}

pub(super) fn check_aliases(
    definitions: &Definitions,
    entries: &[(Kind, &Declared<'_>)],
) -> Vec<Diagnostic>
    requires { HasTraits definitions.now.items }
{
    let (mut errors, mut types) = (Vec::new(), Inference::new());
    for &(kind, entry) in entries {
        if kind != Kind::Other {
            continue;
        }
        types.clear();
        if let Err((span, error)) = headers::check_alias_bounds(definitions, &mut types, entry) {
            errors.push(Diagnostic::new(entry.file, span, error));
        }
    }
    errors
}

pub(super) fn check_negative_impl(
    definitions: &Definitions,
    id: ItemId,
    trait_id: ItemId,
    header: &Item,
) -> Result<(), Error> {
    let items = definitions.items();
    if !definitions
        .impls(Some(trait_id), Head::Named(id))
        .is_empty()
    {
        return Err(Error::Impl(ImplError::WithheldAndImplemented));
    }
    if let Some(of) = items.find(id)
        && !headers::is_unconditional(items, header, of)
    {
        return Err(Error::Impl(ImplError::ConditionalNegativeImpl));
    }
    Ok(())
}

pub(super) fn wrongly_opened(items: &Items, globs: &[Glob]) -> Vec<Diagnostic> {
    let mut errors = Vec::new();
    for it in globs {
        if !it.opens_module_or_enum(items) {
            errors.push(Diagnostic::at(it.place, Error::ExpectedModule));
        }
    }
    errors
}

fn check_levels(definitions: &Definitions, item: &Item) -> Result<(), Error> {
    if !item.table().knows_its_levels() {
        Err(Error::Level(LevelError::LevelTooHigh))
    } else if changes_levels(definitions.items(), item) {
        Err(Error::Level(LevelError::RingChangesLevels))
    } else {
        Ok(())
    }
}

/// An item that defines what an earlier one does.
pub(super) fn second_definition(items: &Items) -> Option<base::ItemId> {
    let mut defined = Vec::new();
    for item in items.added() {
        if let Some(linked) = item.defines() {
            if defined.contains(&linked) {
                return Some(item.id());
            }
            defined.push(linked);
        }
    }
    None
}

fn check_members(
    definitions: &Definitions,
    locations: &[Place<'_>],
    item: &Item,
    errors: &mut Vec<Diagnostic>,
)
    requires { IsIn definitions.now.items item.now }
{
    if let types::ItemKind::Impl(it) = item.kind()
        && it.implements().is_none()
    {
        let items = definitions.items();
        for &id in items.known_impl(item.id()).members() {
            if definitions.is_member_elsewhere(item, items.present(id).name()) {
                let place = super::place_of(locations, id);
                errors.push(Diagnostic::at(place, Error::DuplicateName));
            }
        }
    }
}

fn cyclic_constants(definitions: &Definitions, locations: &[Place<'_>]) -> Vec<Diagnostic> {
    let (mut constants, mut named) = (Vec::new(), HashMap::new());
    for location in locations {
        if let ItemKind::Const {
            value: Some(value),
            ..
        } = location.item.kind()
        {
            constants.push(location.id);
            named.insert(
                location.id,
                cycles::named_constants(definitions, location.id, value),
            );
        }
    }

    let cyclic = cycles::find_cycles(&constants, &named);
    let mut errors = Vec::new();
    for location in locations {
        if cyclic.contains(&location.id) {
            errors.push(diagnostic(location, Error::CyclicConstant));
        }
    }
    errors
}

pub(super) fn is_computed_constant(item: &Item) -> bool {
    item.constant().is_some() && item.literal().is_none()
}

fn diagnostic(location: &Place<'_>, error: Error) -> Diagnostic {
    Diagnostic::new(location.file, location.item.span(), error)
}
