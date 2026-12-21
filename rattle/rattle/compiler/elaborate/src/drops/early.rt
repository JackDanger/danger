// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Dropping what a `match` leaves of an enum before its arms join.
//!
//! After the join, each field that any arm left would need a flag. The drops can move up only past
//! statements that couldn't tell, such as one that passes on the `match`'s value.

ghost {
  from Rattle.elaborate.specs.Internal.Drafting use Edits, Has, HasOp, HasValue, HasValues, IsWhole
};
ghost { from Rattle.elaborate.specs.Internal.Typing use Fits };

use crate::context::Context;
use crate::draft::Draft;
use crate::draft::balance::{Mark, mark};
use crate::draft::rewriting::Rewrite;
use crate::drops::moves::Flow;
use crate::drops::needs_memory;
use crate::op::{Name, Op, Rvalue, Value};
use crate::place::{Place, Use};
use base::Span;
use limits::MAX_FLAGGED_FIELDS;

type Release = Option<(Place, Span)>;

/// What a statement means to a release that follows it.
#[derive(Clone, Copy)]
enum Effect {
    None,
    Stops,
    /// It is a release that should move.
    Starts(Place, Span),
    Opens,
    Arm,
    /// With whether control goes on from it to the next statement.
    Closes(bool),
    Exits(usize),
}

/// Says whether the draft has changed.
pub(crate) fn drop_early(cx: &Context<'_>, draft: &mut Draft, flow: &Flow) -> bool
    requires {
        Fits cx.now.types draft.old × (flow.now.places ≤ draft.old.places) × IsWhole draft.old
    }
    ensures { Edits draft.old draft.new }
{
    // An opening's scope has no level of its own.
    if flow.drops().len() <= MAX_FLAGGED_FIELDS || !cx.openings.is_empty() {
        return false;
    }
    let crowded = crowded_releases(draft, flow);
    if crowded.is_empty() {
        return false;
    }

    let mut effects = effects(cx, draft);
    stop_at_drops(&mut effects, flow);
    start_at(cx, &mut effects, draft, &crowded);
    let mut out = Rewrite::new(draft, None, Vec::new());
    insert(&mut out, move_up(effects));
    let Some(ops) = out.finish() else {
        return false;
    };
    draft.set_ops(ops);
    true
}

/// The positions of those that test the flags of many variants' fields.
fn crowded_releases(draft: &Draft, flow: &Flow) -> Vec<usize>
    requires { flow.now.places ≤ draft.now.places }
{
    let (all, mut crowded) = (flow.drops(), Vec::new());
    let (mut position, mut count) = (0, 0usize);
    for index in 0..all.len() {
        let it = all[index];
        if it.needs_flag && draft.places().is_in_payload(it.place) {
            if it.position != position {
                position = it.position;
                count = 0;
            }
            if count == MAX_FLAGGED_FIELDS {
                crowded.push(position);
            }
            count = count.saturating_add(1);
        }
    }
    crowded
}

fn effects(cx: &Context<'_>, draft: &Draft) -> Vec<Effect>
    requires { Fits cx.now.types draft.now }
{
    let (mut all, mut around) = (Vec::new(), Vec::new());
    while let Some((op, _, _)) = draft.op(all.len()) {
        let effect = if is_quiet(cx, draft, op) {
            Effect::None
        } else {
            effect_of(op, &mut around)
        };
        all.push(effect);
    }
    all
}

fn effect_of(op: Op, around: &mut Vec<bool>) -> Effect {
    if let Op::Exit(level, _) = op {
        return Effect::Exits(level.index());
    }
    match mark(op) {
        Mark::Plain => Effect::Stops,
        Mark::Opens(_) => {
            around.push(!matches!(op, Op::Loop | Op::Await { .. }));
            Effect::Opens
        }
        Mark::Arm(_) => Effect::Arm,
        Mark::Close => Effect::Closes(around.pop().unwrap_or(false)),
    }
}

/// Whether neither the program nor the borrow checker can tell if a drop comes before it or after.
/// A release's own drops aren't counted.
fn is_quiet(cx: &Context<'_>, draft: &Draft, op: Op) -> bool
    requires { HasOp draft.now op × Fits cx.now.types draft.now }
{
    match op {
        Op::Release(place) => !needs_memory(cx, draft.places(), place),
        Op::Ascribe(place, ..) => is_apart(cx, draft, place),
        Op::Assign(place, Rvalue::Value(value)) => {
            is_apart(cx, draft, place) && is_value_apart(cx, draft, value)
        }
        Op::Assign(place, Rvalue::Construct(_, fields)) => {
            is_apart(cx, draft, place) && are_apart(cx, draft, draft.values(fields))
        }
        _ => false,
    }
}

fn are_apart(cx: &Context<'_>, draft: &Draft, values: &[Value]) -> bool
    requires { HasValues draft.now values.now × Fits cx.now.types draft.now }
{
    for index in 0..values.len() {
        if !is_value_apart(cx, draft, values[index]) {
            return false;
        }
    }
    true
}

fn is_value_apart(cx: &Context<'_>, draft: &Draft, value: Value) -> bool
    requires { HasValue draft.now value × Fits cx.now.types draft.now }
{
    match value {
        Value::Copy(place) | Value::Move(place) => is_apart(cx, draft, place),
        Value::Constant(..) => true,
    }
}

/// Whether it is a variable that is only used whole, and neither borrows nor is borrowed.
fn is_apart(cx: &Context<'_>, draft: &Draft, place: Place) -> bool
    requires { Has draft.now place × Fits cx.now.types draft.now }
{
    let places = draft.places();
    places.step(place).is_none()
        && !places.has_children(place)
        && !needs_memory(cx, places, place)
        && cx.is_closed(places.ty(place))
}

fn stop_at_drops(effects: &mut Vec<Effect>, flow: &Flow) {
    for found in flow.drops() {
        set(effects, found.position, Effect::Stops);
    }
}

/// A value that borrows stays, so that the borrow checker's answer doesn't change. So does one that has
/// parts in variables of their own, which a quiet statement might move.
fn start_at(cx: &Context<'_>, effects: &mut Vec<Effect>, draft: &Draft, positions: &[usize])
    requires { Fits cx.now.types draft.now }
{
    for &position in positions {
        if let Some((Op::Release(place), span, _)) = draft.op(position)
            && cx.is_closed(draft.places().ty(place))
            && !draft.places().is(place, Use::HoldsEmptied)
        {
            set(effects, position, Effect::Starts(place, span));
        }
    }
}

fn set(effects: &mut Vec<Effect>, position: usize, effect: Effect) {
    if let Some(it) = effects.get_mut(position) {
        *it = effect;
    }
}

/// Gives what to drop after each statement, from the last to the first.
fn move_up(mut effects: Vec<Effect>) -> Vec<Release> {
    // What follows the end of each open statement, and what follows the present one.
    let (mut at_ends, mut next, mut all) = (vec![None], None, Vec::new());
    while let Some(effect) = effects.pop() {
        let passes = matches!(effect, Effect::None | Effect::Closes(true));
        all.push(if passes { None } else { next.take() });
        match effect {
            Effect::None | Effect::Stops => {}
            Effect::Starts(place, span) => next = Some((place, span)),
            Effect::Opens => {
                at_ends.pop();
            }
            Effect::Arm => next = at_ends.last().copied().unwrap_or(None),
            Effect::Closes(_) => at_ends.push(next),
            Effect::Exits(level) => next = at_ends.get(level).copied().unwrap_or(None),
        }
    }
    all
}

fn insert(out: &mut Rewrite<'_>, mut releases: Vec<Release>)
    ensures { out.new ≡ out.old }
{
    for position in 0..releases.len() {
        if let Some((op, span, name)) = out.draft().op(position) {
            out.push(op, span, name);
        }
        if let Some(Some((place, span))) = releases.pop() {
            out.push(Op::DropEarly(place), span, Name::None);
        }
    }
}
