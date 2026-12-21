// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finds the move that left a place empty for a use.
//!
//! A state doesn't say where a place was moved, since only an error needs that. So this walks the body
//! again, watching the moves before some point, and bisects for the first one that reaches the use.

ghost { from Rattle.body.specs.Ranges use CanStart };
ghost { from Rattle.borrowck.specs.Ids.Body use body_of };

use super::{Moves, Visit, WATCHED};
use crate::Error;
use crate::context::Context;
use base::{Diagnostics, Span};
use body::Point;

/// Asks whether a move at one of the first `count` points reaches a visit's use.
#[derive(Clone, Copy)]
pub(super) struct Watch {
    visit: Visit,
    count: u32,
    is_reached: bool,
}

impl Watch {
    pub(super) fn none() -> Self {
        Watch::new(Visit::Parameters, 0)
    }

    fn new(visit: Visit, count: u32) -> Self {
        Watch {
            visit,
            count,
            is_reached: false,
        }
    }

    #[inline(always)]
    pub(super) fn mark_at(&self, point: Point) -> u8 {
        if point.index() < self.count {
            WATCHED
        } else {
            0
        }
    }

    pub(super) fn note_use(&mut self, visit: Visit, found: u8) {
        if visit == self.visit && found & WATCHED != 0 {
            self.is_reached = true;
        }
    }
}

/// Only the first use of a moved value gets its move, since each one takes many walks.
#[cold]
pub(super) fn report(
    context: &Context<'_>,
    errors: &[(Visit, Span, Error)],
    out: &mut Diagnostics<Error>,
)
    requires { CanStart (body_of context.now) }
{
    let mut is_first = true;
    for &(visit, span, error) in errors {
        if is_first && matches!(error, Error::UseOfMoved { .. }) {
            let site = first_move(context, visit).unwrap_or(span);
            out.report(span, Error::UseOfMoved { site });
            is_first = false;
        } else {
            out.report(span, error);
        }
    }
}

fn first_move(context: &Context<'_>, visit: Visit) -> Option<Span>
    requires { CanStart (body_of context.now) }
{
    let point_count = context.function.on_cancel().end().index();
    let (mut low, mut high) = (0, point_count);
    while low < high {
        let middle = low + (high - low) / 2;
        if is_reached(context, Watch::new(visit, middle + 1)) {
            high = middle;
        } else {
            low = middle + 1;
        }
    }

    if low < point_count {
        Some(context.function.site(Point::from_index(low)).span())
    } else {
        None
    }
}

fn is_reached(context: &Context<'_>, watch: Watch) -> bool
    requires { CanStart (body_of context.now) }
{
    let mut moves = Moves::new();
    moves.watch = watch;
    moves.find_errors(context);
    moves.watch.is_reached
}
