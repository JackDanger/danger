// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which small variables are worth copying.
//!
//! An `await` that suspends copies its locals to the frame, and back when it resumes. A variable that
//! lives in the frame costs nothing then, but each of its uses goes through memory.

ghost { from Rattle.elaborate.specs.Internal.Drafting use Has };

use crate::draft::Draft;
use crate::frame::Liveness;
use crate::op::{Op, Value};
use crate::place::{Origin, Place, Use};
use limits::MAX_COPIES_AT_AWAIT;
use std::collections::HashSet;

/// The variables of a loop that never awaits are copied first, and then those that cross only one.
pub(super) fn not_worth_copying(draft: &Draft, liveness: &Liveness) -> HashSet<usize> {
    let (mut counts, mut found) = (vec![0; liveness.awaits().len()], HashSet::new());
    let in_scope = awaits_in_scope(draft, liveness);
    for is_hot in [true, false] {
        for index in 0..draft.places().len() {
            let variable = draft.places().at(index);
            if may_move(draft, liveness, variable)
                && liveness.is_hot(variable) == is_hot
                && let Some(crossed) = counts.get_mut(liveness.awaits_crossed(variable))
                && !try_copying(crossed, is_hot)
                // In the frame it would keep its field to the end of its scope.
                && matches!(in_scope.get(variable.index()), Some(&all) if all / 2 <= crossed.len())
            {
                found.insert(variable.index());
            }
        }
    }
    found
}

/// Proofs count a loop's turns by the locals that it tests, and temporaries may have to be in locals.
fn may_move(draft: &Draft, liveness: &Liveness, variable: Place) -> bool
    requires { Has draft.now variable }
{
    let places = draft.places();
    places.is(variable, Use::Suspended)
        && !places.is(variable, Use::Shared)
        && !places.is(variable, Use::Lent)
        && !places.is(variable, Use::Dropped)
        && !liveness.is_tested(variable)
        && matches!(places.origin(variable), Origin::Variable(it) if it.name.len() > 0)
}

/// `crossed` has how many copies each of its `await`s makes so far.
fn try_copying(crossed: &mut [u32], is_hot: bool) -> bool {
    if (crossed.len() > 1 && !is_hot) || crossed.contains(&MAX_COPIES_AT_AWAIT) {
        return false;
    }
    for count in crossed {
        *count = count.saturating_add(1);
    }
    true
}

/// By place.
fn awaits_in_scope(draft: &Draft, liveness: &Liveness) -> Vec<usize> {
    let mut counts = vec![0usize; draft.places().len() as usize];
    for &position in liveness.awaits() {
        count_in_scope(draft, position, &mut counts);
    }
    counts
}

fn count_in_scope(draft: &Draft, position: usize, counts: &mut [usize]) {
    let Some((Op::Await { live, .. }, _, _)) = draft.op(position) else {
        return;
    };
    for &value in draft.values(live) {
        if let Value::Copy(variable) = value
            && let Some(count) = counts.get_mut(variable.index())
        {
            *count = count.saturating_add(1);
        }
    }
}
