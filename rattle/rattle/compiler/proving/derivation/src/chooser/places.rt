// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What each use of a place needs of the context, and what it leaves.

ghost { from Rattle.body.specs.Ranges use HasPoint, HasVariable };
ghost { from Rattle.derivation.specs.Handles.Chooser use Grows, IsFor, KeepsEdges };
ghost { from Rattle.derivation.specs.Handles.Input use body_of };
ghost {
  from Rattle.derivation.specs.Handles.Tables use HasPath, HasRoute, IsOperandOf, most, origin_needs
};
ghost { from RattleLemmas.Options use IfSome };

use crate::chooser::lifetimes::stop_holding;
use crate::chooser::{Chooser, Input};
use crate::context::State;
use crate::lifetime::Lifetime;
use crate::path::{Path, Paths, Projection, Route};
use crate::step::{Reason, Rule};
use base::Id;
use body::{Declaration, Home, Operand, Point, Variable};
use borrowck::Origin;
use stack::Stack;
use types::{Access, Ty};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Use {
    Reading,
    Changing,
    /// Under a flag.
    Dropping,
    Overwriting,
}

/// Whether the state of `other` rules out this use of `path`.
#[inline]
fn conflicts(paths: &Paths, how: Use, path: Path, other: Path, state: State) -> bool
    requires path { HasPath paths.now path }
    requires other { HasPath paths.now other }
{
    if paths.at(path).root != paths.at(other).root {
        return false;
    }
    let contains = paths.may_contain(path, other);
    if !contains && !paths.may_contain(other, path) {
        return false;
    }

    let replaces = how == Use::Overwriting && paths.must_contain(path, other);
    let detaches = replaces && paths.is_behind_reference_in(path, other);
    match state {
        State::Lent(Access::Shared, _) => how != Use::Reading && !detaches,
        State::Lent(..) => !detaches,
        State::Moved => how != Use::Dropping && !replaces,
        State::NeedsDrop => false,
        State::Pinned => contains && how != Use::Reading && !replaces,
        State::Expired => !replaces,
        State::InvariantBroken => contains && (!replaces || paths.is_borrowed(other)),
    }
}

impl Chooser {
    // Uses

    #[inline]
    pub(crate) fn permit(&mut self, how: Use, path: Path)
        requires { HasPath self.old.out.paths path }
        ensures { Grows self.old self.new }
    {
        while let Some((other, state)) = self.find_conflict(how, path) {
            if let State::Lent(_, Some(local)) = state {
                stop_holding(self, local);
            }
            if state.is_loan() {
                return self.give_up(Reason::StillLent);
            } else if state == State::Pinned {
                return self.give_up(Reason::Pinned);
            } else if state != State::InvariantBroken || !self.restore(other) {
                return self.give_up(Reason::MayBeMissing);
            }
        }
    }

    #[inline]
    pub(crate) fn find_conflict(&self, how: Use, path: Path) -> Option<(Path, State)>
        requires { HasPath self.now.out.paths path }
        ensures { IfSome result (λ conflict. HasPath self.now.out.paths conflict.0) }
    {
        for (other, state) in self.context.may_be() {
            if conflicts(&self.out.paths, how, path, *other, *state)
                && !(how == Use::Dropping && self.is_broken_by_a_move(*other, *state))
            {
                return Some((*other, *state));
            }
        }
        None
    }

    /// Where a field was moved, the flag of the whole is clear. Any other way restores it before they join.
    fn is_broken_by_a_move(&self, path: Path, state: State) -> bool
        requires { HasPath self.now.out.paths path }
    {
        state == State::InvariantBroken
            && self
                .context
                .find_inside(&self.out.paths, path, State::Moved)
                .is_some()
    }

    /// Any use but reading.
    #[inline]
    pub(crate) fn change(&mut self, how: Use, path: Path)
        requires { HasPath self.old.out.paths path }
        ensures { Grows self.old self.new }
    {
        self.permit(how, path);
        self.context.forget_existing(&self.out.paths, path);

        let mut rest = path;
        while let Some((parent, projection)) = self.out.paths.at(rest).from {
            if projection == Projection::UnderInvariant {
                self.add_state(parent, State::InvariantBroken);
            }
            rest = parent;
        }
    }

    /// A change that leaves the place with a new value.
    pub(crate) fn modify(&mut self, path: Path)
        requires { HasPath self.old.out.paths path }
        ensures { Grows self.old self.new }
    {
        self.change(Use::Changing, path);
        self.record_change(path);
    }

    #[inline]
    pub(crate) fn overwrite(&mut self, path: Path)
        requires { HasPath self.old.out.paths path }
        ensures { Grows self.old self.new }
    {
        self.change(Use::Overwriting, path);
        self.context.clear(&self.out.paths, path);
    }

    #[inline]
    pub(crate) fn move_out(&mut self, path: Path)
        requires { HasPath self.old.out.paths path }
        ensures { Grows self.old self.new }
    {
        self.change(Use::Changing, path);
        match self.out.paths.at(path).from {
            Some(_) => self.add_state(path, State::Moved),
            None => self.context.forget(self.out.paths.at(path).root),
        }
    }

    #[inline]
    pub(crate) fn record_change(&mut self, path: Path)
        requires { HasPath self.old.out.paths path }
        ensures { Grows self.old self.new }
    {
        self.last_change = self.changes.add(self.last_change, Some(path));
    }

    pub(crate) fn add_state(&mut self, path: Path, state: State)
        requires { HasPath self.old.out.paths path }
        ensures { KeepsEdges self.old self.new }
    {
        self.context.add_state(&self.out.paths, path, state);
    }

    // Variables

    #[inline]
    fn use_variable(&mut self, variable: Variable)
        ensures { Grows self.old self.new }
    {
        self.require(self.context.has_value(variable), Reason::MayBeMissing);
    }

    #[inline]
    pub(crate) fn consume(&mut self, operand: Operand)
        requires { IsOperandOf self.old.out.paths operand }
        ensures { Grows self.old self.new }
    {
        match operand {
            Operand::Copy(variable) => {
                self.use_variable(variable);
                self.permit(Use::Reading, self.out.paths.whole(variable));
            }
            Operand::Move(variable) => {
                self.use_variable(variable);
                self.move_out(self.out.paths.whole(variable));
            }
            Operand::Constant(..) => {}
        }
    }

    #[inline]
    pub(crate) fn define(
        &mut self,
        input: &Input<'_>,
        point: Point,
        variable: Variable,
        slots: &[(Origin, Lifetime)],
    )
        requires input { IsFor input.now self.old }
        requires point { HasPoint (body_of input.now) point }
        requires variable { HasVariable (body_of input.now) variable }
        requires slots { most origin_needs slots.now ≤ self.old.out.lifetimes }
        ensures { Grows self.old self.new }
    {
        self.overwrite(self.out.paths.whole(variable));
        self.record_change(self.out.paths.whole(variable));
        self.forget_old_value(input, point, variable);
        self.context.add_variable(variable, slots);
    }

    #[inline]
    fn forget_old_value(&mut self, input: &Input<'_>, point: Point, variable: Variable)
        requires input { IsFor input.now self.old }
        requires point { HasPoint (body_of input.now) point }
        requires variable { HasVariable (body_of input.now) variable }
        ensures { Grows self.old self.new }
    {
        if self.context.has(variable) {
            // The statement itself may read the old value.
            if !input
                .solved
                .is_used_later(variable, input.solved.during(point))
            {
                self.discard(input, variable);
            }
            self.context.forget(variable);
        }
    }

    /// Gives up a variable's value, if it has one.
    #[inline]
    pub(crate) fn discard(&mut self, input: &Input<'_>, variable: Variable)
        requires { IsFor input.now self.old }
        ensures { KeepsEdges self.old self.new }
    {
        if !self.context.has(variable) {
            return;
        }
        self.emit_discard(input, variable);
        self.context.forget(variable);
    }

    /// Only a value that has a lifetime or is pinned needs a step.
    #[inline]
    fn emit_discard(&mut self, input: &Input<'_>, variable: Variable)
        requires input { IsFor input.now self.old }
        requires variable { HasVariable (body_of input.now) variable }
        ensures { KeepsEdges self.old self.new }
    {
        if self.has_lifetime(input.ranged().declaration(variable).ty) {
            self.restore_all_in(variable, true);
            self.emit_with(
                Rule::Discard(variable),
                !self.context.has_only_ended_lifetimes(variable)
                    && !self
                        .context
                        .may_be_empty(&self.out.paths, self.out.paths.whole(variable)),
            );
        } else if self.context.has_state(
            &self.out.paths,
            self.out.paths.whole(variable),
            State::Pinned,
        ) {
            // Its scope can't end until this step has unpinned it.
            self.emit(Rule::Discard(variable));
        }
    }

    #[inline]
    fn has_lifetime(&self, ty: Ty) -> bool
        requires { ty.index < length self.now.has_lifetimes }
    {
        *self.has_lifetimes.at(Id::new(ty.index()))
    }

    /// A value with a lifetime stays until that ends, since it may owe an invariant.
    pub(crate) fn discard_dead_locals(&mut self, input: &Input<'_>)
        requires { IsFor input.now self.old }
        ensures { Grows self.old self.new }
    {
        let mut variables = self.context.variables();
        while let Some(variable) = variables.pop() {
            let Declaration { home, ty, .. } = *input.ranged().declaration(variable);
            if self.last_uses.is_dead(variable, self.point)
                && home == Home::InLocal
                && !self.has_lifetime(ty)
                && !self.dropped.contains(variable)
            {
                self.emit(Rule::Discard(variable));
                self.context.forget(variable);
            }
        }
    }

    /// A part that has been dropped, or still will be, needs no step.
    pub(crate) fn discard_part(&mut self, input: &Input<'_>, path: Path)
        requires input { IsFor input.now self.old }
        requires path { HasPath self.old.out.paths path }
        ensures { KeepsEdges self.old self.new }
    {
        let paths = &self.out.paths;
        let ty = input.ranged().places().ty(paths.at(path).place);
        if input.source().may_borrow_uniquely(ty)
            && self.context.has(paths.at(path).root)
            && !self.context.may_be_empty(paths, path)
            && !self.context.has_state(paths, path, State::NeedsDrop)
        {
            self.emit(Rule::DiscardPart(self.out.paths.at(path).place));
        }
    }

    /// Shows that a place is there. A proof by hand changes no more than the path that this gives.
    #[inline]
    pub(crate) fn reach(&mut self, route: Route) -> Option<Path>
        requires { HasRoute self.old.out.paths route }
        ensures grows { Grows self.old self.new }
        ensures path { IfSome result (HasPath self.new.out.paths) }
    {
        let path = match route {
            Route::Exact(path) => path,
            Route::Inside(whole) => {
                self.give_up(Reason::CustomOwnership);
                whole
            }
            Route::Unknown(reason) => {
                self.give_up(reason);
                return None;
            }
        };
        self.use_variable(self.out.paths.at(path).root);
        self.show_exists(path);
        Some(path)
    }

    // Ghost steps

    /// The outer parts go first.
    fn show_exists(&mut self, path: Path)
        requires { HasPath self.old.out.paths path }
        ensures { Grows self.old self.new }
    {
        let (mut conditional, mut rest) = (Stack::new(), path);
        while let Some((parent, projection)) = self.out.paths.at(rest).from {
            if matches!(
                projection,
                Projection::InVariant(_) | Projection::AtIndex(_)
            ) {
                conditional.push((rest, self.out.paths.at(parent).place, projection));
            }
            rest = parent;
        }

        while let Some((part, whole, projection)) = conditional.pop() {
            if !self.context.existing().contains(&part) {
                self.emit(Rule::ShowExists(whole, projection));
                self.context.add_existing(part);
            }
        }
    }

    /// Restores the inner invariants first. It fails if any part of the value may be missing.
    pub(crate) fn restore(&mut self, path: Path) -> bool
        requires { HasPath self.old.out.paths path }
        ensures { KeepsEdges self.old self.new }
    {
        let is_whole = self.context.has_value(self.out.paths.at(path).root)
            && !self.context.may_be_empty(&self.out.paths, path)
            && self
                .context
                .find_inside(&self.out.paths, path, State::Moved)
                .is_none();
        if !is_whole {
            return false;
        }

        let (mut outer, mut next) = (Stack::new(), Some(path));
        while let Some(part) = next {
            next = self
                .context
                .find_inside(&self.out.paths, part, State::InvariantBroken);
            if next.is_some() {
                outer.push(part);
            } else {
                self.emit(Rule::RestoreInvariant(self.out.paths.at(part).place));
                self.context
                    .remove_state(&self.out.paths, part, State::InvariantBroken);
                next = outer.pop();
            }
        }
        true
    }

    /// Restores the invariants in a variable, or only those that it owes to a lender.
    pub(crate) fn restore_all_in(&mut self, variable: Variable, only_borrowed: bool)
        ensures { KeepsEdges self.old self.new }
    {
        for index in (0..self.context.may_be().len()).rev() {
            let states = self.context.may_be();
            if index < states.len()
                && let (path, State::InvariantBroken) = states[index]
                && self.out.paths.at(path).root == variable
                && (!only_borrowed || self.out.paths.is_borrowed(path))
            {
                self.restore(path);
            }
        }
    }
}
