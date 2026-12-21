// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Refusing to lose a linear struct that is split.
//!
//! Such a struct is dropped field by field, so the borrow checker never asks about the whole. Moving a
//! piece out uses it up, and one has to be out on every way to its release.

ghost { from Rattle.elaborate.specs.Internal.Drafting use Has, HasAll, IsBalanced };
ghost { from Rattle.elaborate.specs.Internal.Ends use Holds };
ghost { from Rattle.elaborate.specs.Internal.Typing use Extends, Fits };

use crate::Error;
use crate::context::Context;
use crate::draft::Draft;
use crate::drops::moves::{Flow, Piece};
use crate::place::{Place, Places, Step, Use};
use base::checked::to_u32;

pub(crate) fn refuse_lost_structs(cx: &mut Context<'_>, draft: &Draft, structs: Vec<Place>)
    requires known { Fits cx.old.types draft.now × IsBalanced draft.now }
    requires has { HasAll draft.now structs }
    ensures typed { Extends cx.old.types cx.new.types }
{
    if structs.is_empty() {
        return;
    }

    let (mut flow, mut parts) = (releases_of(draft.places(), &structs), structs.clone());
    for whole in 0..structs.len() {
        add_pieces(&mut flow, draft, structs[whole], to_u32(whole), &mut parts);
    }
    flow.run(draft, &parts);
    if let Some(lost) = flow.drops().first() {
        cx.report(lost.span, Error::LosesLinear);
    }
}

pub(crate) fn split_linear_structs(cx: &mut Context<'_>, draft: &Draft) -> Vec<Place>
    requires known { Fits cx.old.types draft.now }
    ensures typed { Extends cx.old.types cx.new.types }
    ensures has { HasAll draft.now result }
{
    let (places, mut found, mut index) = (draft.places(), Vec::new(), 0);
    while index < places.len() {
        let place = places.at(index);
        if is_split_linear_struct(cx, draft, place) {
            found.push(place);
        }
        index += 1;
    }
    found
}

fn is_split_linear_struct(cx: &mut Context<'_>, draft: &Draft, place: Place) -> bool
    requires known { Fits cx.old.types draft.now × Has draft.now place }
    ensures typed { Extends cx.old.types cx.new.types }
{
    let (places, ty) = (draft.places(), draft.places().ty(place));
    places.is(place, Use::Split)
        && has_separate_part(places, place)
        && matches!(cx.definition(ty), Some(it) if !it.is_dropped_whole())
        && cx.is_linear(ty)
}

pub(crate) fn holds_any(places: &Places, whole: Place, structs: &[Place]) -> bool
    requires { Holds places.now whole }
{
    let mut next = Some(whole);
    while let Some(part) = next {
        if number_among(structs, part).is_some() {
            return true;
        }
        next = places.next_within(whole, part, places.is(part, Use::Split));
    }
    false
}

fn number_among(structs: &[Place], place: Place) -> Option<usize> {
    structs
        .binary_search_by_key(&place.index(), |it| it.index())
        .ok()
}

/// A variable that a pattern has moved a whole struct to is split with no such part.
fn has_separate_part(places: &Places, whole: Place) -> bool
    requires { Holds places.now whole }
{
    let mut next = places.last_child(whole);
    while let Some(part) = next {
        if is_moved(places, part) || places.is(part, Use::Split) || places.is(part, Use::Released) {
            return true;
        }
        next = places.earlier_sibling(part);
    }
    false
}

fn is_moved(places: &Places, place: Place) -> bool
    requires { Holds places.now place }
{
    places.is(place, Use::Moved) || places.is(place, Use::Unpacked)
}

/// An enum's fields aren't pieces, since the enum has to move before they can.
fn add_pieces(flow: &mut Flow, draft: &Draft, place: Place, whole: u32, parts: &mut Vec<Place>)
    requires { Has draft.now place × HasAll draft.now parts.old }
    ensures { HasAll draft.now parts.new }
{
    let places = draft.places();
    let mut next = places.last_child(place);
    while let Some(inside) = next {
        let is_payload = matches!(places.step(inside), Some(Step::Payload { .. }));
        if !is_payload && is_moved(places, inside) {
            let part = to_u32(parts.len());
            flow.add_piece(places, inside, Piece { part, whole });
            parts.push(inside);
        }
        next = places.next_within(place, inside, !is_payload);
    }
}

/// A flow in which each struct is released with every place that it is in.
fn releases_of(places: &Places, structs: &[Place]) -> Flow {
    let (mut flow, mut index) = (Flow::new(), 0);
    while index < places.len() {
        let place = places.at(index);
        if places.is(place, Use::Released) && places.has_children(place) {
            add_release(&mut flow, places, place, structs);
        }
        index += 1;
    }
    flow
}

fn add_release(flow: &mut Flow, places: &Places, released: Place, structs: &[Place])
    requires { Holds places.now released }
{
    let mut next = Some(released);
    while let Some(part) = next {
        if let Some(number) = number_among(structs, part) {
            flow.add_released(to_u32(number), part);
        }
        next = places.next_within(released, part, true);
    }
    flow.end_release(released);
}
