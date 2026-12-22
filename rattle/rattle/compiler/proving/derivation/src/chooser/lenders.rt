// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A reference can't show an invariant while a field is lent from under it, as the field's last value isn't
//! known yet. So a local that holds one stays past its scope, until its lifetime ends or a join loses it.

ghost { from Rattle.derivation.specs.Handles.Chooser use IsFor };
ghost { from Rattle.derivation.specs.Handles.Tables use HasPath };

use crate::chooser::{Chooser, Input};
use crate::context::State;
use crate::path::Path;
use body::{Home, Variable};
use types::Access;

pub(crate) fn may_stay(chooser: &Chooser, input: &Input<'_>, variable: Variable) -> bool
    requires input { IsFor input.now chooser.now }
    requires variable { variable.field-0 < chooser.now.out.paths.variables }
{
    let is_by_hand = chooser.outer_lifetimes.is_some();
    input.ranged().declaration(variable).home == Home::InLocal
        && !chooser.dropped.contains(variable)
        && !is_by_hand
}

/// The end of any of a lender's lifetimes would discard it, so they all last if nothing conflicts.
pub(crate) fn is_held_lender(chooser: &Chooser, variable: Variable) -> bool {
    lends_under_invariant(chooser, variable) && !chooser.released.contains(&variable)
}

/// One that stayed can't change its type, so it is discarded instead.
pub(crate) fn is_past_scope(chooser: &Chooser, input: &Input<'_>, variable: Variable) -> bool {
    variable.index() >= input.ranged().parameter_count() && !chooser.in_scope.contains(&variable)
}

pub(crate) fn lends_under_invariant(chooser: &Chooser, variable: Variable) -> bool {
    let paths = &chooser.out.paths;
    for (path, state) in chooser.context.may_be() {
        if *state == State::InvariantBroken
            && paths.at(*path).root == variable
            && paths.is_borrowed(*path)
            && lends_uniquely_from(chooser, *path)
        {
            return true;
        }
    }
    false
}

fn lends_uniquely_from(chooser: &Chooser, whole: Path) -> bool
    requires { HasPath chooser.now.out.paths whole }
{
    for (path, state) in chooser.context.may_be() {
        if matches!(*state, State::Lent(access, _) if access != Access::Shared)
            && chooser.out.paths.may_contain(whole, *path)
        {
            return true;
        }
    }
    false
}
