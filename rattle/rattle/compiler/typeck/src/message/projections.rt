// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The names of associated types. One is a part of a witness, and source names it by that bound's subject.

ghost { from Rattle.types.specs.Table use Has };

use base::ItemId;
use types::proved::Inference;
use types::{Head, Item, ItemKind, Items, Parameter, Part, Table, Ty};

/// A parameter, or a part of a part of one, and so on.
#[derive(Drop)]
struct Route {
    parameter: u32,
    /// From the last to the first.
    parts: Vec<u32>,
}

/// Such as `I::Item`, if a bound of the item `id` gives the type.
pub(super) fn projection_name(
    items: &Items,
    inference: &Inference,
    id: ItemId,
    ty: Ty,
) -> Option<String>
    requires { Has inference.now.table ty }
{
    let (mut whole, mut parts) = (ty, Vec::new());
    while let Head::Part(index) = inference.head(whole) {
        parts.push(index);
        whole = *inference.children(whole).first()?;
    }
    let Head::Parameter(parameter) = inference.head(whole) else {
        return None;
    };
    name_in(items, items.find(id)?, Route { parameter, parts })
}

/// A subject that isn't a parameter or an associated type gives way to the trait's name.
fn name_in(items: &Items, item: &Item, mut route: Route) -> Option<String> {
    let (parameters, mut rest) = (item.generics().parameters(), String::new());
    for _ in 0..parameters.len() {
        let (trait_id, subject) = match parameters.get(route.parameter as usize)? {
            Parameter::Type(name) | Parameter::Const(name) => {
                return Some(format!("{}{rest}", name.as_str()));
            }
            Parameter::Witness(bound) => split(item.table(), *bound)?,
        };
        rest = format!("{}{rest}", segments(items, trait_id, &route.parts)?);
        let Some(outer) = route_of(item.table(), subject) else {
            return Some(format!("{}{rest}", items.find(trait_id)?.name()));
        };
        route = outer;
    }
    None
}

/// Such as `::IntoIter::Item`, for these parts of a witness of the trait.
fn segments(items: &Items, mut trait_id: ItemId, parts: &[u32]) -> Option<String> {
    let mut text = String::new();
    for &index in parts.iter().rev() {
        let item = items.find(trait_id)?;
        match part_of(item, index)? {
            Part::Type(name) => text.push_str(&format!("::{}", name.as_str())),
            Part::Witness(bound) => {
                let (next, subject) = split(item.table(), *bound)?;
                text.push_str(&segment_for(item, subject)?);
                trait_id = next;
            }
            Part::Family(_) => return None,
        }
    }
    Some(text)
}

/// For the subject of one of a trait's bounds, if that is `Self` or one of its own associated types.
fn segment_for(item: &Item, subject: Ty) -> Option<String> {
    let route = route_of(item.table(), subject)?;
    match route.parts.as_slice() {
        [] if route.parameter == 0 => Some(String::new()),
        &[own] if let Some(Part::Type(name)) = part_of(item, own) => Some(
            format!("::{}", name.as_str()),
        ),
        _ => None,
    }
}

fn part_of(item: &Item, index: u32) -> Option<&Part> {
    match item.kind() {
        ItemKind::Trait(it) => it.parts().get(index as usize),
        _ => None,
    }
}

/// A bound's trait and subject.
fn split(table: &Table, bound: Ty) -> Option<(ItemId, Ty)> {
    if table.has(bound)
        && let Head::Bound { trait_id, .. } = table.head_at(bound)
    {
        return Some((trait_id, *table.children_at(bound).first()?));
    }
    None
}

fn route_of(table: &Table, mut ty: Ty) -> Option<Route> {
    let mut parts = Vec::new();
    while table.has(ty) {
        match table.head_at(ty) {
            Head::Parameter(parameter) => return Some(Route { parameter, parts }),
            Head::Part(index) => parts.push(index),
            _ => return None,
        }
        ty = *table.children_at(ty).first()?;
    }
    None
}
