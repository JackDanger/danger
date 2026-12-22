// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Walking nested bodies to any depth.

ghost { from RattleLemmas.Options use MatchOption };

use crate::handle::Extent;
use crate::{Body, Point};

/// A position in a function's statements. For each body that it has entered, it keeps a frame with
/// what its user does when that body ends.
#[derive(Drop)]
pub struct Walk<F> {
    /// What is left of the innermost body.
    rest: Body,
    /// Each frame with what is left of the body around it, the outermost first.
    open: Vec<(F, Body)>,
}

impl<F> Walk<F> {
    pub fn new() -> Self
        ensures open { result.open ≡ [] }
        ensures rest { result.rest.field-0.end ≡ 0 }
    {
        Walk {
            rest: Body(Extent::EMPTY),
            open: Vec::new(),
        }
    }

    pub fn over(body: Body) -> Self
        ensures rest { result.rest ≡ body }
        ensures open { result.open ≡ [] }
    {
        Walk {
            rest: body,
            open: Vec::new(),
        }
    }

    /// Forgets an earlier walk, but keeps its memory.
    pub fn start(&mut self, body: Body)
    where
        F: Drop,
        ensures rest { self.new.rest ≡ body }
        ensures open { self.new.open ≡ [] }
    {
        self.rest = body;
        self.open.clear();
    }

    /// The innermost body's next statement. The walk moves on by one point, so it goes through what
    /// the statement contains unless `go_to` passes that.
    #[inline]
    pub fn next_point(&mut self) -> Option<Point>
        ensures point {
            let rest = self.old.rest.field-0 in
            MatchOption result
              (rest.end ≤ rest.start)
              λ it. (it.field-0 ≡ rest.start) × (rest.start < rest.end)
        }
        ensures moves {
            MatchOption result
              (self.new ≡ self.old)
              λ it. self.new ≡ record self.old { rest.field-0.start = it.field-0 + 1 }
        }
    {
        let Extent { start, end } = self.rest.0;
        if start >= end {
            return None;
        }
        self.rest.0.start = start + 1;
        Some(Point(start))
    }

    /// Goes on from this point of the innermost body.
    #[inline]
    pub fn go_to(&mut self, point: Point)
        ensures { self.new ≡ record self.old { rest.field-0.start = point.field-0 } }
    {
        self.rest.0.start = point.0;
    }

    /// Walks `inner` before the rest of the innermost body.
    #[inline]
    pub fn enter(&mut self, inner: Body, frame: F)
        ensures rest { self.new.rest ≡ inner }
        ensures open { self.new.open ≡ self.old.open ++ [ (frame, self.old.rest) ] }
    {
        self.open.push((frame, self.rest));
        self.rest = inner;
    }

    /// Goes back to the body around the innermost one, if there is one.
    #[inline]
    pub fn leave(&mut self) -> Option<F>
        ensures {
            MatchOption result
              ((self.old.open ≡ []) × (self.new.open ≡ []))
              λ frame. self.old.open ≡ self.new.open ++ [ (frame, self.new.rest) ]
        }
    {
        let (frame, outer) = self.open.pop()?;
        self.rest = outer;
        Some(frame)
    }

    /// What `enter` has kept, the outermost first.
    pub fn open(&self) -> &[(F, Body)]
        ensures { result.now ≡ self.now.open }
    {
        &self.open
    }
}
