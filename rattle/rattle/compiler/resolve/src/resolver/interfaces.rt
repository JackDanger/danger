// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An item can't show a type or a trait that is less visible than the item is reachable.
//!
//! It shows those in its signature, its value's type, its visible fields and its parameters' defaults, but
//! not those in its bounds. It is reachable by a path, or because something reachable mentions it.
//!
//! Most items pass by their written visibility. Reach is worked out only if one doesn't.

mod reach;

use super::Place;
use crate::definitions::Home;
use crate::definitions::supertraits::{implied_traits, push_supertraits};
use crate::headers::RESULT;
use crate::{Definitions, Diagnostic, Error};
use base::{ItemId, Span};
use parallel::{Cut, cheap_cuts};
use pool::Pool;
use reach::{Reach, narrower, written};
use syntax::{AnyNode, Form, Nonterminal, Reader, Step};
use types::{Head, Item, ItemKind, Origin, Parameter, Part, Table, Ty, Visibility};
use walk::Seen;

/// A type or a trait, and the visibility of the field that has it, if any.
type Mention = (ItemId, Visibility);

/// Whether an item is wrong if it is as reachable as it is visible.
pub(super) fn any_in_doubt(pool: &Pool, definitions: &Definitions, places: &[Place<'_>]) -> bool {
    let found = pool.map(&cheap_cuts(pool, places.len()), |cut| {
        any_in_doubt_among(definitions, places, *cut)
    });
    found.contains(&true)
}

fn any_in_doubt_among(definitions: &Definitions, places: &[Place<'_>], cut: Cut) -> bool {
    let reach = Reach::as_written();
    for index in cut.start()..cut.end().min(places.len()) {
        if hidden_at(definitions, &reach, &places[index]).is_some() {
            return true;
        }
    }
    false
}

/// The same for an item that isn't among the definitions yet.
pub(crate) fn is_in_doubt(definitions: &Definitions, item: &Item, home: Home) -> bool {
    first_hidden(
        definitions,
        &Reach::as_written(),
        item,
        item.visibility(),
        home,
    )
    .is_some()
}

pub(super) fn check_interfaces(definitions: &Definitions, places: &[Place<'_>]) -> Vec<Diagnostic> {
    let (reach, mut errors) = (Reach::new(definitions, places), Vec::new());
    for place in places {
        if let Some(hidden) = hidden_at(definitions, &reach, place) {
            let span = span_of_name(definitions, place, hidden).unwrap_or(place.item.span());
            errors.push(Diagnostic::new(place.file, span, Error::PrivateInInterface));
        }
    }
    errors
}

fn hidden_at(definitions: &Definitions, reach: &Reach, place: &Place<'_>) -> Option<ItemId> {
    let item = definitions.items().find(place.id)?;
    let shower = returner(item).unwrap_or(place.id);
    let home = definitions.home(shower)?;

    // A test counts as public only for its runner.
    if home.owner.is_none() && matches!(place.item.visibility(), syntax::Visibility::Private) {
        return None;
    }
    first_hidden(
        definitions,
        reach,
        item,
        reach.of(definitions, shower),
        home,
    )
}

/// The function whose future or `impl Trait` an impl is for.
fn returner(item: &Item) -> Option<ItemId> {
    let ItemKind::Impl(it) = item.kind() else {
        return None;
    };
    match it.origin() {
        Origin::Coroutine(id) | Origin::Opaque(id) => Some(id),
        _ => None,
    }
}

/// Something that the item shows, and that isn't visible wherever the item is seen.
fn first_hidden(
    definitions: &Definitions,
    reach: &Reach,
    item: &Item,
    own: Visibility,
    home: Home,
) -> Option<ItemId> {
    if definitions.settings_of(home.module).private_in_interfaces {
        return None;
    }
    let seen = match home.owner {
        Some(owner) => narrower(
            definitions,
            own,
            reach_of_members(definitions, reach, owner)?,
        ),
        None => own,
    };

    for &(id, field) in &shown(definitions, item) {
        let needed = narrower(definitions, seen, field);
        if !definitions
            .names()
            .is_at_least(written(definitions, id), needed)
        {
            return (!is_implied(definitions, item)).then_some(id);
        }
    }
    None
}

/// An impl's members are of no use without each type in its header. It is `None` for an impl of a trait,
/// whose members show only what the trait's do.
fn reach_of_members(definitions: &Definitions, reach: &Reach, owner: ItemId) -> Option<Visibility> {
    let item = definitions.items().find(owner)?;
    let ItemKind::Impl(it) = item.kind() else {
        return Some(reach.of(definitions, owner));
    };
    if it.implements().is_some() {
        return None;
    }

    let (mut least, mut header) = (Visibility::Public, Vec::new());
    add_mentions(
        definitions,
        item,
        it.self_ty(),
        Visibility::Public,
        &mut header,
    );
    for &(id, _) in &header {
        least = narrower(definitions, least, reach.of(definitions, id));
    }
    Some(least)
}

/// Whether an `impl Trait` has this impl only for the sake of a subtrait, which may be a sealed one.
fn is_implied(definitions: &Definitions, item: &Item) -> bool {
    let items = definitions.items();
    let (Some(function), Some(trait_id)) = (returner(item), items.implemented_by(item.id())) else {
        return false;
    };

    let mut implied = Vec::new();
    for other in items.added() {
        if returner(other) == Some(function) {
            add_supertraits(definitions, other.id(), &mut implied);
        }
    }
    implied.contains(&trait_id)
}

fn add_supertraits(definitions: &Definitions, impl_id: ItemId, ids: &mut Vec<ItemId>) {
    if let Some(id) = definitions.items().implemented_by(impl_id)
        && let Some(declared) = definitions.items().find(id)
    {
        push_supertraits(declared, ids);
    }
}

fn shown(definitions: &Definitions, item: &Item) -> Vec<Mention> {
    let mut found = Vec::new();
    for &(ty, visibility) in &shown_types(item) {
        add_mentions(definitions, item, ty, visibility, &mut found);
    }
    found
}

fn shown_types(item: &Item) -> Vec<(Ty, Visibility)> {
    let mut found = Vec::new();
    if let Some(ty) = own_type(item) {
        found.push((ty, Visibility::Public));
    }
    for &(index, ty) in item.generics().defaults() {
        if index >= item.generics().inherited() {
            found.push((ty, Visibility::Public));
        }
    }

    if let ItemKind::Type(it) = item.kind() {
        for variant in it.variants() {
            for field in variant.fields() {
                found.push((field.ty(), field.visibility()));
            }
        }
    }
    for part in promised_parts(item) {
        if let Part::Witness(bound) = part {
            found.push((*bound, Visibility::Public));
        }
    }
    found
}

/// A required method's future or `impl Trait` is a family, whose parts are its bounds.
fn promised_parts(item: &Item) -> &[Part] {
    let is_result = item.name().contains(RESULT);
    match item.kind() {
        ItemKind::Trait(it) if is_result => it.parts(),
        _ => &[],
    }
}

fn own_type(item: &Item) -> Option<Ty> {
    match item.kind() {
        ItemKind::Alias(ty) | ItemKind::Static(ty) | ItemKind::ThreadLocal(ty) => Some(*ty),
        ItemKind::Impl(it) => returner(item).and(it.implements()),
        _ => item.ty(),
    }
}

/// It leaves out what only a witness has.
fn add_mentions(
    definitions: &Definitions,
    item: &Item,
    ty: Ty,
    visibility: Visibility,
    found: &mut Vec<Mention>,
) {
    let (table, mut pending, mut seen) = (item.table(), vec![ty], Seen::new());
    while let Some(part) = pending.pop() {
        if table.has(part)
            && !matches!(table.head_at(part), Head::Impl(_) | Head::BuiltIn(_))
            && seen.is_new(part)
        {
            if let Some(id) = named_by(definitions, item, part) {
                found.push((id, visibility));
            }
            if table.head_at(part) == Head::Dyn {
                push_named_bounds(definitions, table, table.children_at(part), &mut pending);
            } else {
                pending.extend_from_slice(table.children_at(part));
            }
        }
    }
}

/// Those of a `dyn`, without their supertraits.
fn push_named_bounds(definitions: &Definitions, table: &Table, listed: &[Ty], out: &mut Vec<Ty>) {
    let mut traits = Vec::new();
    for &bound in listed {
        traits.extend(id_at(table, bound));
    }

    let implied = implied_traits(definitions.items(), traits);
    for &bound in listed {
        if !matches!(id_at(table, bound), Some(id) if implied.contains(&id)) {
            out.push(bound);
        }
    }
}

/// An associated type names its trait, if that is one of the item's bounds.
fn named_by(definitions: &Definitions, item: &Item, ty: Ty) -> Option<ItemId> {
    let table = item.table();
    if !table.has(ty) {
        return None;
    }
    let Head::Part(index) = table.head_at(ty) else {
        return id_at(table, ty);
    };

    let witness = *table.children_at(ty).first()?;
    let trait_id = trait_of_parameter(item, witness)?;
    let ItemKind::Trait(declared) = definitions.items().find(trait_id)?.kind() else {
        return None;
    };
    matches!(declared.parts().get(index as usize)?, Part::Type(_)).then_some(trait_id)
}

fn trait_of_parameter(item: &Item, witness: Ty) -> Option<ItemId> {
    let table = item.table();
    if table.has(witness)
        && let Head::Parameter(index) = table.head_at(witness)
        && let Some(Parameter::Witness(bound)) = item.generics().parameters().get(index as usize)
    {
        return id_at(table, *bound);
    }
    None
}

fn id_at(table: &Table, ty: Ty) -> Option<ItemId> {
    if table.has(ty)
        && let Head::Named(id) | Head::Bound { trait_id: id, .. } = table.head_at(ty)
    {
        return Some(id);
    }
    None
}

/// Where an item spells another's name, outside its private fields. It may go through an alias instead.
fn span_of_name(definitions: &Definitions, place: &Place<'_>, id: ItemId) -> Option<Span> {
    let name = definitions.items().find(id)?.name();
    let piece = syntax::parse_piece(Nonterminal::Item, place.item.written()).ok()?;
    let span = find_name(&mut piece.reader(), name)?;
    let start = place.item.span().start().saturating_add(span.start());
    Some(Span::new(start, span.len()))
}

fn find_name(reader: &mut Reader<'_, '_>, name: &str) -> Option<Span> {
    let mut is_enum = false;
    while let Some(step) = reader.step() {
        if let Step::Enter {
            node,
            written: text,
            ..
        } = step
        {
            is_enum |= node.form() == Form::Enum;
            if !is_enum && is_bare_field(node) {
                reader.pass();
            } else if text.as_str() == name {
                return Some(node.span());
            }
        }
    }
    None
}

fn is_bare_field(node: AnyNode<'_>) -> bool {
    node.form() == Form::Field
        && matches!(node.children().get(1), Some(it) if it.form() == Form::Absent)
}
