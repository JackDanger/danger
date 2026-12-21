// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A lifetime begins when a type first mentions it, and ends when no live type does.

ghost { from Rattle.body.specs.Ranges use HasPoint };
ghost { from Rattle.derivation.specs.Handles.Chooser use Grows, IsFor, KeepsEdges };
ghost { from Rattle.derivation.specs.Handles.Input use body_of };
ghost { from Rattle.derivation.specs.Handles.Tables use HasLifetime, most, origin_needs };
ghost { from RattleLemmas.Options use IfSome };

use crate::chooser::lenders::{is_held_lender, is_past_scope, may_stay};
use crate::chooser::{Chooser, Input};
use crate::context::{Slot, State};
use crate::lifetime::{Atoms, Lifetime};
use crate::set::Set;
use crate::step::{Cause, Reason, Rule};
use body::{Point, Variable};
use borrowck::{Atom, LocalLifetime, Moment, Origin};

impl Chooser {
    pub(crate) fn begin(&mut self, local: LocalLifetime)
        ensures { KeepsEdges self.old self.new }
    {
        if self.context.begin(local) {
            self.begun.push(local);
            self.emit(Rule::BeginLifetime(local));
        }
    }

    // Only programs with a loan that has to be followed path by path come here.
}

/// Brings the context's lifetimes to what they are at this moment.
#[inline]
pub(crate) fn arrive(chooser: &mut Chooser, input: &Input<'_>, moment: Moment)
    requires { IsFor input.now chooser.old }
    ensures { Grows chooser.old chooser.new }
{
    end_dead_lifetimes(chooser, input, moment);
    if input.solution.depends_on_path() {
        follow_path(chooser, input, moment);
    }
}

#[inline]
pub(crate) fn end_dead_lifetimes(chooser: &mut Chooser, input: &Input<'_>, moment: Moment)
    requires { IsFor input.now chooser.old }
    ensures { Grows chooser.old chooser.new }
{
    // A loan's end may free the lifetimes that its lender held.
    let mut count = 0;
    while !chooser.context.alive().is_empty() && chooser.context.alive().len() != count {
        count = chooser.context.alive().len();
        let needed = needed_at(chooser, input, moment);
        end_all_but(chooser, input, &needed);
    }
}

fn is_needed(chooser: &Chooser, input: &Input<'_>, slot: Slot, moment: Moment) -> bool
    requires input { IsFor input.now chooser.now }
    requires slot { slot.variable.field-0 < chooser.now.out.paths.variables }
{
    input.solution.is_live(slot.origin, moment)
        || is_held(chooser, slot.variable)
        || is_held_lender(chooser, slot.variable) && may_stay(chooser, input, slot.variable)
        || is_held_in_part(chooser, slot.variable)
}

fn needed_at(chooser: &Chooser, input: &Input<'_>, moment: Moment) -> Set<LocalLifetime>
    requires { IsFor input.now chooser.now }
{
    let mut needed = needed_by_hidden(input, moment);
    for slot in chooser.context.slots() {
        if let Some(lifetime) = slot.lifetime
            && is_needed(chooser, input, *slot, moment)
        {
            let mut rest = lifetime;
            while let Some((Atom::Local(local), others)) = chooser.out.lifetimes.at(rest).parts {
                needed.insert(local);
                rest = others;
            }
        }
    }
    needed
}

/// A hidden type mentions no lifetime, but its methods work only while its `dyn`'s lasts.
fn needed_by_hidden(input: &Input<'_>, moment: Moment) -> Set<LocalLifetime> {
    let (mut atoms, mut needed) = (Vec::new(), Set::new());
    input.solution.push_hidden_atoms(moment, &mut atoms);
    for atom in atoms.as_slice() {
        if let Atom::Local(local) = *atom {
            needed.insert(local);
        }
    }
    needed
}

/// The newest go first, so a reborrow's last value is known when its lender's is wanted.
pub(crate) fn end_all_but(chooser: &mut Chooser, input: &Input<'_>, needed: &Set<LocalLifetime>)
    requires { IsFor input.now chooser.old }
    ensures { Grows chooser.old chooser.new }
{
    let mut unneeded = Vec::new();
    for (position, local) in chooser.context.alive().iter().enumerate() {
        if !needed.contains(*local) && position >= chooser.outer_lifetimes.unwrap_or(0) {
            unneeded.push(*local);
        }
    }

    while let Some(local) = unneeded.pop() {
        retire_users(chooser, input, local);
        chooser.emit(Rule::EndLifetime(local));
        chooser.context.end(&chooser.out.lifetimes, local);
    }
}

/// Discards what mentions a lifetime, or releases it if it may still be dropped or saved.
fn retire_users(chooser: &mut Chooser, input: &Input<'_>, local: LocalLifetime)
    requires { IsFor input.now chooser.old }
    ensures { Grows chooser.old chooser.new }
{
    let mut last = None;
    for index in (0..chooser.context.slots().len()).rev() {
        if let Some(Slot { variable, .. }) = slot_with(chooser, local, index)
            && last != Some(variable)
        {
            last = Some(variable);
            if must_stay(chooser, variable) || has_lent_storage(chooser, variable) {
                release(chooser, input, variable, local);
            } else {
                chooser.discard(input, variable);
            }
        }
    }
}

/// A drop's contract needs all of its type's lifetimes, so they last until then if nothing conflicts.
#[inline]
pub(crate) fn is_held(chooser: &Chooser, variable: Variable) -> bool {
    chooser.dropped.contains(variable) && !chooser.released.contains(&variable)
}

/// A local that is partly lent or moved can't outlast a lifetime, and an `await` that saves it needs it.
fn is_held_in_part(chooser: &Chooser, variable: Variable) -> bool
    requires { variable.field-0 < chooser.now.out.paths.variables }
{
    chooser.last_uses.may_be_saved(variable, chooser.point)
        && is_partly_away(chooser, variable)
        && !chooser.released.contains(&variable)
}

/// For a loan that is in the way.
#[cold]
pub(crate) fn stop_holding(chooser: &mut Chooser, local: LocalLifetime)
    ensures { KeepsEdges chooser.old chooser.new }
{
    for index in 0..chooser.context.slots().len() {
        if let Some(slot) = slot_with(chooser, local, index)
            && (is_held(chooser, slot.variable)
                || is_held_lender(chooser, slot.variable)
                || is_held_in_part(chooser, slot.variable))
        {
            chooser.released.push(slot.variable);
        }
    }
}

fn must_stay(chooser: &Chooser, variable: Variable) -> bool
    requires { variable.field-0 < chooser.now.out.paths.variables }
{
    chooser.dropped.contains(variable) || chooser.last_uses.may_be_saved(variable, chooser.point)
}

fn release(chooser: &mut Chooser, input: &Input<'_>, variable: Variable, local: LocalLifetime)
    requires input { IsFor input.now chooser.old }
    requires variable { variable.field-0 < chooser.old.out.paths.variables }
    ensures { Grows chooser.old chooser.new }
{
    let (paths, whole) = (&chooser.out.paths, chooser.out.paths.whole(variable));
    if !chooser.context.will_drop(paths, variable) && chooser.context.may_be_empty(paths, whole) {
        return;
    }

    if is_partly_away(chooser, variable)
        && !chooser.kept.contains(&variable)
        && !has_lent_storage(chooser, variable)
    {
        chooser.discard(input, variable);
        chooser.add_state(whole, State::Expired);
    } else {
        chooser.restore_all_in(variable, false);
        chooser.emit(Rule::Release(variable, local));
    }
}

/// Whether a part of it that isn't behind a reference may be lent.
fn has_lent_storage(chooser: &Chooser, variable: Variable) -> bool
    requires { variable.field-0 < chooser.now.out.paths.variables }
{
    let paths = &chooser.out.paths;
    for (path, state) in chooser.context.may_be() {
        if state.is_loan()
            && paths.strictly_contains(paths.whole(variable), *path)
            && !paths.is_borrowed(*path)
        {
            return true;
        }
    }
    false
}

/// Whether a part of it may be lent or moved.
fn is_partly_away(chooser: &Chooser, variable: Variable) -> bool
    requires { variable.field-0 < chooser.now.out.paths.variables }
{
    for (path, state) in chooser.context.may_be() {
        if (state.is_loan() || *state == State::Moved)
            && chooser
                .out
                .paths
                .strictly_contains(chooser.out.paths.whole(variable), *path)
        {
            return true;
        }
    }
    false
}

/// The slot at this index, if it is still there and mentions the lifetime.
fn slot_with(chooser: &Chooser, local: LocalLifetime, index: usize) -> Option<Slot>
    ensures { IfSome result λ it. it.variable.field-0 < chooser.now.out.paths.variables }
{
    let slot = *chooser.context.slots().get(index)?;
    if chooser.out.lifetimes.mentions(slot.lifetime?, local) {
        Some(slot)
    } else {
        None
    }
}

/// Begins whatever they mention. It gives them as a step lists them, and as a context holds them.
#[inline]
pub(crate) fn lifetimes_of(
    chooser: &mut Chooser,
    input: &Input<'_>,
    point: Point,
    origins: &[Origin],
) -> (Vec<Atoms>, Vec<(Origin, Lifetime)>)
    requires { HasPoint (body_of input.now) point }
    ensures grows { Grows chooser.old chooser.new }
    ensures slots { most origin_needs result.1 ≤ chooser.new.out.lifetimes }
{
    let (mut lifetimes, mut slots) = (Vec::new(), Vec::new());
    for origin in origins {
        let lifetime = lifetime_of(chooser, input, *origin, input.solved.during(point));
        lifetimes.push(chooser.out.lifetimes.atoms(lifetime));
        slots.push((*origin, lifetime));
    }
    (lifetimes, slots)
}

fn lifetime_of(chooser: &mut Chooser, input: &Input<'_>, origin: Origin, moment: Moment) -> Lifetime
    ensures grows { Grows chooser.old chooser.new }
    ensures lifetime { HasLifetime chooser.new.out.lifetimes result }
{
    let mut atoms = std::mem::take(&mut chooser.atoms);
    atoms.clear();
    input.solution.push_atoms(origin, moment, &mut atoms);

    let mut lifetime = Lifetime::STATIC;
    for atom in atoms.as_slice() {
        if let Atom::Local(local) = *atom {
            chooser.begin(local);
        }
        lifetime = chooser.out.lifetimes.meet(*atom, lifetime);
    }
    chooser.atoms = atoms;
    lifetime
}

#[cold]
pub(crate) fn follow_path(chooser: &mut Chooser, input: &Input<'_>, moment: Moment)
    requires { IsFor input.now chooser.old }
    ensures { Grows chooser.old chooser.new }
{
    let mut alive = chooser.context.alive().to_vec();
    while let Some(local) = alive.pop() {
        if input.solution.is_given_to_caller(local, moment) {
            stop_holding(chooser, local);
            check_retyping(chooser, input, local, moment);
            chooser.emit(Rule::GiveToCaller(local));
            chooser
                .context
                .give_to_caller(&mut chooser.out.lifetimes, local);
        }
    }

    let variables = chooser.context.variables();
    for variable in variables.as_slice() {
        if let Some(slots) = chooser.context.lifetimes(*variable) {
            shorten(chooser, input, *variable, slots, moment);
        }
    }
}

/// Giving a lifetime to the caller changes each type that mentions it.
fn check_retyping(chooser: &mut Chooser, input: &Input<'_>, local: LocalLifetime, moment: Moment)
    requires { IsFor input.now chooser.old }
    ensures { Grows chooser.old chooser.new }
{
    for index in (0..chooser.context.slots().len()).rev() {
        let Some(
            Slot {
                variable,
                position,
                origin,
                ..
            },
        ) = slot_with(chooser, local, index)
        else {
            continue;
        };
        if input.solution.is_covariant(origin)
            && !input.source().is_in_dyn_or_fn(variable, position)
            && !is_past_scope(chooser, input, variable)
        {
            continue;
        }

        if input.solved.is_used_later(variable, moment) || must_stay(chooser, variable) {
            chooser.failure = Some(Cause::new(Reason::FixedLifetime, chooser.point));
        } else {
            chooser.discard(input, variable);
        }
    }
}

fn shorten(
    chooser: &mut Chooser,
    input: &Input<'_>,
    variable: Variable,
    mut slots: Vec<(Origin, Lifetime)>,
    moment: Moment,
)
    requires input { IsFor input.now chooser.old }
    requires slots { most origin_needs slots ≤ chooser.old.out.lifetimes }
    requires variable { variable.field-0 < chooser.old.out.paths.variables }
    ensures { Grows chooser.old chooser.new }
{
    let (mut shorter, mut is_changed) = (Vec::new(), false);
    for index in 0..slots.len() {
        let (origin, old) = slots[index];
        if input.solution.is_live(origin, moment) {
            let new = lifetime_of(chooser, input, origin, moment);
            is_changed |= new != old;
            slots[index] = (origin, new);
        }
        shorter.push(chooser.out.lifetimes.atoms(slots[index].1));
    }
    if !is_changed {
        return;
    }

    if is_past_scope(chooser, input, variable) {
        return chooser.discard(input, variable);
    }
    if is_partly_away(chooser, variable) {
        chooser.failure = Some(Cause::new(Reason::FixedLifetime, chooser.point));
    }
    chooser.emit(Rule::Shorten(variable, shorter));
    chooser.context.forget(variable);
    chooser.context.add_variable(variable, &slots);
}
