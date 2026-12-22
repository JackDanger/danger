// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What each way into a join gives up. A `&mut` in an enum that is partly lent or moved can end only while
//! the variant is known, so it ends before the join that forgets that.

ghost { from Rattle.body.specs.Ranges use HasPoint };
ghost { from Rattle.derivation.specs.Handles.Chooser use IsFor, KeepsEdges };
ghost { from Rattle.derivation.specs.Handles.Input use body_of };
ghost { from Rattle.derivation.specs.Handles.Sizes use Covers };
ghost { from Rattle.derivation.specs.Handles.Tables use HasPath };
ghost { from Rattle.derivation.specs.Handles.Walk use HasContext };
ghost { from RattleLemmas.Options use IfSome };

use crate::chooser::{Chooser, Input};
use crate::context::{Context, State};
use crate::path::{Path, Paths};
use body::{Point, Statement};
use types::Access;

/// An enum that loses a field and its variant is of no more use, unless this way will drop it whole.
pub(crate) fn discard_lost_parts(chooser: &mut Chooser, input: &Input<'_>, joined: &Context)
    requires input { IsFor input.now chooser.old }
    requires joined { HasContext chooser.old.out joined.now }
    ensures { KeepsEdges chooser.old chooser.new }
{
    for (path, state) in joined.may_be() {
        if *state == State::Moved
            && let Some(lost) = lost_with(chooser, joined, *path)
        {
            chooser.discard_part(input, lost);
            chooser.add_state(lost, State::Moved);
        }
    }
}

/// What this way has to give up, since the join may lack `moved`.
fn lost_with(chooser: &Chooser, joined: &Context, moved: Path) -> Option<Path>
    requires { HasPath chooser.now.out.paths moved }
    ensures { IfSome result (HasPath chooser.now.out.paths) }
{
    let (paths, own) = (&chooser.out.paths, &chooser.context);
    let lost = paths.known_prefix(moved, joined.existing());
    let was_lost_earlier = own.has_state(paths, moved, State::Moved)
        && paths.known_prefix(moved, own.existing()) == lost;
    if was_lost_earlier || is_left_to_a_drop(paths, own, lost) {
        return None;
    }
    Some(lost)
}

fn is_left_to_a_drop(paths: &Paths, context: &Context, part: Path) -> bool
    requires context { Covers paths.now context.now }
    requires part { HasPath paths.now part }
{
    for (path, state) in context.may_be() {
        if *state == State::NeedsDrop && paths.may_contain(*path, part) {
            return true;
        }
    }
    false
}

/// Takes from the join after `point` each enum that stays lent, and that has no later use.
pub(crate) fn lose_lent_enums(
    chooser: &Chooser,
    input: &Input<'_>,
    point: Point,
    changed: &[Path],
    joined: &mut Context,
)
    requires input { IsFor input.now chooser.now }
    requires point { HasPoint (body_of input.now) point }
    requires joined { HasContext chooser.now.out joined.old }
    ensures { HasContext chooser.now.out joined.new }
{
    while let Some(lost) = find_lent_enum(chooser, input, point, changed, joined) {
        joined.lose(&chooser.out.paths, lost);
    }
}

fn find_lent_enum(
    chooser: &Chooser,
    input: &Input<'_>,
    point: Point,
    changed: &[Path],
    joined: &Context,
) -> Option<Path>
    requires input { IsFor input.now chooser.now }
    requires point { HasPoint (body_of input.now) point }
    requires joined { HasContext chooser.now.out joined.now }
    ensures { IfSome result (HasPath chooser.now.out.paths) }
{
    let (paths, after) = (&chooser.out.paths, input.solved.after(point));
    for (path, state) in joined.may_be() {
        if state.is_loan()
            && let Some(whole) = forgotten_enum(paths, changed, joined, *path)
            && (matches!(*state, State::Lent(Access::Unique | Access::Pinned, None))
                || !input.solved.is_used_later(paths.at(whole).root, after))
            && !is_pointed_to(paths, joined, whole)
            && !is_ever_dropped(chooser, input, whole)
        {
            return Some(whole);
        }
    }
    None
}

/// The enum whose reference leads to `lent`, if the join has it but forgets its variant or its fields.
fn forgotten_enum(paths: &Paths, changed: &[Path], joined: &Context, lent: Path) -> Option<Path>
    requires joined { Covers paths.now joined.now }
    requires lent { HasPath paths.now lent }
    ensures { IfSome result (HasPath paths.now) }
{
    let whole = paths.unconditional_prefix(lent);
    if !paths.is_borrowed(lent) || paths.is_borrowed(whole) || joined.may_be_empty(paths, whole) {
        return None;
    }

    let is_known = paths.is_borrowed(paths.known_prefix(lent, joined.existing()));
    if is_known && !changed.contains(&whole) {
        return None;
    }
    Some(whole)
}

/// Whether any of its own bytes may be lent.
fn is_pointed_to(paths: &Paths, joined: &Context, whole: Path) -> bool
    requires joined { Covers paths.now joined.now }
    requires whole { HasPath paths.now whole }
{
    for (path, state) in joined.may_be() {
        if state.is_loan() && !paths.is_borrowed(*path) && overlap(paths, *path, whole) {
            return true;
        }
    }
    false
}

fn is_ever_dropped(chooser: &Chooser, input: &Input<'_>, whole: Path) -> bool
    requires input { IsFor input.now chooser.now }
    requires whole { HasPath chooser.now.out.paths whole }
{
    let paths = &chooser.out.paths;
    for index in 0..input.point_count() {
        if let Statement::Drop(place, _) | Statement::Replace(place, ..) = *input
            .ranged()
            .statement(Point::from_index(index))
            && let Some(path) = paths.of(place)
            && overlap(paths, path, whole)
        {
            return true;
        }
    }
    false
}

fn overlap(paths: &Paths, one: Path, other: Path) -> bool
    requires one { HasPath paths.now one }
    requires other { HasPath paths.now other }
{
    paths.may_contain(one, other) || paths.may_contain(other, one)
}
