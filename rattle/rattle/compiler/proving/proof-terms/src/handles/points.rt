// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Statements' numbers, and sequences of statements.

ghost { from Rattle.body.specs.Ranges use HasPoint, points_of };
ghost { from Rattle.proof_terms.specs.Internal.Keys use equal_keys, same_keys };
ghost { from Rattle.proof_terms.specs.Internal.Subject use body_of };
ghost { from RattleLemmas.Tests use ◌==◌ };

use super::{Function, Site};
use base::Span;

#[derive(Clone, Copy)]
pub(crate) struct Point<'a> {
    pub(super) of: Function<'a>,
    pub(super) point: body::Point,
    ghost is_listed: { HasPoint (body_of of) point },
}

impl<'a> Point<'a> {
    pub(super) fn new(of: Function<'a>, point: body::Point) -> Self
        requires { HasPoint (body_of of) point }
    {
        Point { of, point }
    }

    pub(crate) fn get(self) -> body::Point {
        self.point
    }

    pub(crate) fn index(self) -> u32 {
        self.point.index()
    }

    pub(super) fn end(self) -> body::Point {
        self.of.ranged().end_of(self.point)
    }

    pub(super) fn site(self) -> Site<'a> {
        Site::new(self.of, self.of.ranged().site(self.point))
    }

    pub(crate) fn span(self) -> Span {
        self.site().span()
    }

    pub(crate) fn is_checked_operator(self) -> bool {
        derivation::is_checked_operator(self.of.ranged(), self.point)
    }

    pub(super) fn mentioned(self) -> Vec<body::Variable> {
        derivation::mentioned_at(self.of.ranged(), self.point)
    }

    /// Its MIR. Few functions have proofs by hand, so this erases anew.
    pub(crate) fn lowered(self) -> Option<mir::BodyBuf> {
        if let Some(coroutine) = self.of.coroutine() {
            return coroutine.lowered(self.point);
        }
        let admitted = self.of.plain()?;
        let erasure = lower::Erasure::of_function(admitted).ok()?;
        lower::Context::statement(admitted, &erasure, self.point).ok()
    }

    /// The statement, with all that it contains.
    pub(crate) fn whole(self) -> Body<'a> {
        Body {
            of: self.of,
            start: self.point.index(),
            end: self.of.ranged().end_of(self.point).index(),
        }
    }

    /// All that is written before it.
    pub(crate) fn earlier(self) -> Body<'a> {
        Body {
            of: self.of,
            start: 0,
            end: self.point.index(),
        }
    }
}

impl PartialEq for Point<'_> {
    ghost eq = { λ a b. a.point.field-0 == b.point.field-0 };

    ghost laws = { same_keys λ (it : Self). it.point.field-0 };

    #[total]
    fn eq(&self, other: &Self) -> bool {
        self.point == other.point
    }
}

impl Eq for Point<'_> {
    ghost laws = { equal_keys λ (it : Self). it.point.field-0 };
}

#[derive(Clone, Copy)]
pub(crate) struct Body<'a> {
    of: Function<'a>,
    start: u32,
    end: u32,
    ghost is_listed: { end ≤ points_of (body_of of) },
}

impl<'a> Body<'a> {
    pub(super) fn new(of: Function<'a>, body: body::Body) -> Self
        requires { body.field-0.end ≤ points_of (body_of of) }
    {
        Body {
            of,
            start: body.start().index(),
            end: body.end().index(),
        }
    }

    /// Its first statement, and those after that.
    fn split_first(self) -> Option<(Point<'a>, Body<'a>)> {
        if self.start >= self.end {
            return None;
        }
        let first = body::Point::from_index(self.start);
        let rest = Body {
            of: self.of,
            start: self.of.ranged().end_of(first).index(),
            end: self.end,
        };
        Some((Point::new(self.of, first), rest))
    }

    pub(crate) fn has(self, point: Point<'a>) -> bool {
        self.start <= point.index() && point.index() < self.end
    }

    /// Its statements, without those inside them.
    pub(crate) fn own_points(self) -> Vec<Point<'a>> {
        let (mut all, mut rest) = (Vec::new(), self);
        while let Some((point, others)) = rest.split_first() {
            all.push(point);
            rest = others;
        }
        all
    }

    /// Its statements and those inside them, in written order.
    pub(crate) fn points(self) -> Vec<Point<'a>> {
        let mut all = Vec::new();
        for index in self.start..self.end {
            all.push(Point::new(self.of, body::Point::from_index(index)));
        }
        all
    }
}

/// As `body::Walk`, but it always passes what a statement contains.
#[derive(Drop)]
pub(crate) struct Walk<'a, F> {
    rest: Body<'a>,
    open: Vec<(F, Body<'a>)>,
}

impl<'a, F> Walk<'a, F> {
    pub(crate) fn new(body: Body<'a>) -> Self {
        Walk {
            rest: body,
            open: Vec::new(),
        }
    }

    pub(crate) fn next_point(&mut self) -> Option<Point<'a>> {
        let (point, rest) = self.rest.split_first()?;
        self.rest = rest;
        Some(point)
    }

    pub(crate) fn enter(&mut self, inner: Body<'a>, frame: F) {
        self.open.push((frame, self.rest));
        self.rest = inner;
    }

    pub(crate) fn leave(&mut self) -> Option<F> {
        let (frame, outer) = self.open.pop()?;
        self.rest = outer;
        Some(frame)
    }
}
