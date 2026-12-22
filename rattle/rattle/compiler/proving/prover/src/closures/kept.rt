// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finds the captures that a closure's body only reads. A wrong answer could only fail a proof.

ghost { from Rattle.body.specs.Ranges use HasPlace };
ghost { from Rattle.body.specs.Reading use read };

use crate::generated::SolvedItem;
use body::{Place, Point, Ranged, Rvalue, Statement, Step};
use statements::Summaries;
use types::{Access, Head, ItemKind, Items, LangItem};

#[never_panics]
pub(super) fn note_changed_captures(
    items: &Items,
    solved: &SolvedItem<'_>,
    summaries: &mut Summaries,
) {
    for ((id, _), &body) in solved.item.bodies().iter().zip(solved.ranged.iter()) {
        for closure in solved.item.items() {
            if let ItemKind::Type(definition) = closure.kind()
                && definition.body() == Some(*id)
            {
                summaries.insert_changed_captures(closure.id(), changed_in(items, body));
            }
        }
    }
}

#[never_panics]
fn changed_in(items: &Items, body: Ranged<'_>) -> Vec<u32> {
    let mut changed = Vec::new();
    for index in 0..body.body().end().index() {
        let place = match *body.statement(Point::from_index(index)) {
            Statement::Assign(_, Rvalue::Borrow(Access::Shared, _)) => continue,
            Statement::Assign(_, Rvalue::Reborrow(place)) if is_unique(items, body, place) => place,
            Statement::Assign(
                _,
                Rvalue::Take(place) | Rvalue::Borrow(_, place) | Rvalue::Address(place),
            )
            | Statement::Write(place, _)
            | Statement::Replace(place, _, _) => place,
            _ => continue,
        };
        if let Some(capture) = capture_in(body, place) {
            changed.push(capture);
        }
    }
    changed
}

#[never_panics]
fn is_unique(items: &Items, body: Ranged<'_>, place: Place) -> bool
    requires { HasPlace (read body) place }
{
    let Head::Named(id) = body.table().head_at(body.places().ty(place)) else {
        return true;
    };
    !matches!(
        items.find(id).and_then(|it| it.lang()),
        Some(LangItem::RefSlice | LangItem::RefStr | LangItem::RefDyn)
    )
}

/// The captures are the fields of the first variable.
#[never_panics]
fn capture_in(body: Ranged<'_>, mut place: Place) -> Option<u32>
    requires { HasPlace (read body) place }
{
    let (places, mut outermost) = (body.places(), None);
    if places.root(place).index() != 0 {
        return None;
    }

    while let Some((parent, step)) = places.split(place) {
        if let Step::Field(index) | Step::Payload { index, .. } = step {
            outermost = Some(index);
        }
        place = parent;
    }
    outermost
}
