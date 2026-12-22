// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A variable is pinned before its first pinned borrow, or at an earlier join that has it pinned.

ghost { from Rattle.derivation.specs.Handles.Chooser use Grows, IsFor, KeepsEdges };
ghost { from Rattle.derivation.specs.Handles.Tables use HasPath };
ghost { from Rattle.derivation.specs.Handles.Walk use HasContext };

use crate::chooser::lifetimes::stop_holding;
use crate::chooser::places::Use;
use crate::chooser::{Chooser, Input};
use crate::context::{Context, State};
use crate::path::Path;
use crate::step::{Cause, Reason, Rule};
use body::{Note, Point, Statement};

impl Chooser {
    /// It fails if the variable is lent, or may be missing a part.
    pub(crate) fn pin(&mut self, whole: Path) -> bool
        requires { HasPath self.old.out.paths whole }
        ensures { KeepsEdges self.old self.new }
    {
        if self
            .context
            .has_state(&self.out.paths, whole, State::Pinned)
        {
            return true;
        }
        let variable = self.out.paths.at(whole).root;
        self.restore_all_in(variable, false);
        self.emit(Rule::Pin(variable));

        let conflict = self.find_conflict(Use::Changing, whole);
        if let Some((_, State::Lent(_, Some(local)))) = conflict {
            stop_holding(self, local);
        }
        self.context.has_value(variable) && conflict.is_none()
    }
}

/// For a pinned borrow. The witness that a place is `Unpin` is in a note just before it.
pub(crate) fn needs_pin(chooser: &Chooser, input: &Input<'_>, path: Path) -> bool
    requires input { IsFor input.now chooser.now }
    requires path { HasPath chooser.now.out.paths path }
{
    if let Some(before) = chooser.point.index().checked_sub(1)
        && let Statement::Note(Note::Requires(place, _)) = *input
            .ranged()
            .statement(Point::from_index(before))
        && chooser.out.paths.of(place) == Some(path)
    {
        return false;
    }
    chooser.out.paths.at(path).from.is_none()
}

/// For the uses that a pinned variable allows.
pub(crate) fn unpin(chooser: &mut Chooser, path: Path)
    requires { HasPath chooser.old.out.paths path }
    ensures { Grows chooser.old chooser.new }
{
    chooser
        .context
        .remove_state(&chooser.out.paths, path, State::Pinned);
}

pub(crate) fn pin_as_in(chooser: &mut Chooser, joined: &Context)
    requires { HasContext chooser.old.out joined.now }
    ensures { KeepsEdges chooser.old chooser.new }
{
    for (path, state) in joined.may_be() {
        if *state == State::Pinned
            && chooser.context.has(chooser.out.paths.at(*path).root)
            && !chooser.pin(*path)
        {
            chooser.unplaced = Some(Cause::new(Reason::Pinned, chooser.point));
        }
    }
}
