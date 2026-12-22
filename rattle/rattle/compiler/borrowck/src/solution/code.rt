// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! In the logic, no lifetime varies inside a function's type.

ghost { from Rattle.borrowck.specs.Ids.Facts use HasPlace };
ghost { from Rattle.borrowck.specs.Ids.Tables use Grows };
ghost { from Rattle.borrowck.specs.Ids.Walk use Agree };

use super::{equate_in_code, reaches_caller};
use crate::Subject;
use crate::facts::Facts;
use crate::facts::places::Projection;
use crate::ids::PlaceId;
use crate::regions::Relations;
use crate::signature::{Unmet, lifetime_of, still_unmet};
use base::Id;
use body::Point;
use types::Lifetime;

/// Makes such lifetimes equal. If the body needs one to vary, this gives a statement that is then ill typed.
pub(super) fn fix_in_code(
    facts: &Facts,
    relations: &mut Relations,
    assumed: &[(Subject, Lifetime)],
) -> Option<Point>
    requires { Agree facts.now relations.old.tables }
    ensures { Grows relations.old.tables relations.new.tables }
{
    if !relations.tables.has_in_code() {
        return None;
    }
    let (before, earlier) = (lent_to_caller(facts, relations), still_unmet(relations));
    equate_in_code(relations);

    let (after, unmet) = (lent_to_caller(facts, relations), still_unmet(relations));
    for point in after.as_slice() {
        if !before.contains(point) {
            return Some(*point);
        }
    }
    for bound in unmet.as_slice() {
        let longer = relations.subject(bound.longer);
        if matches!(longer, Subject::Lifetime(_))
            && !assumed.contains(&(longer, lifetime_of(bound.shorter)))
            && !is_among(bound, &earlier)
        {
            return Some(facts.step(bound.step).point);
        }
    }
    None
}

/// A closure's maker may have been asked for such a bound at another lifetime.
fn is_among(bound: &Unmet, others: &[Unmet]) -> bool {
    others
        .iter()
        .any(|it| it.longer == bound.longer && it.shorter == bound.shorter)
}

/// The borrows of the function's own variables that flow into one of its caller's lifetimes.
fn lent_to_caller(facts: &Facts, relations: &mut Relations) -> Vec<Point>
    requires { Agree facts.now relations.old.tables }
    ensures { Grows relations.old.tables relations.new.tables }
{
    let mut points = Vec::new();
    for index in 0..facts.loan_count() {
        let loan = facts.loan(Id::new(index));
        if is_owned(facts, loan.place) && reaches_caller(relations, loan.origin, None) {
            points.push(facts.step(loan.issued).point);
        }
    }
    points
}

fn is_owned(facts: &Facts, inner: PlaceId) -> bool
    requires { HasPlace facts.now inner }
{
    let mut place = inner;
    loop {
        match facts.place(place).projection {
            Projection::Root => return true,
            Projection::Deref(_) | Projection::RawDeref { .. } => return false,
            _ => place = facts.place(place).parent,
        }
    }
}
