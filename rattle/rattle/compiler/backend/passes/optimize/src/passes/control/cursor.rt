// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The rest of a body in the source, with its shapes.

ghost { from Rattle.mir.specs.Bodies use body_of, statement_of };
ghost { from Rattle.mir_optimizer.specs.Control.Cursors use Follows, Takes, TakesNext };
ghost { from Rattle.mir_optimizer.specs.Control.Leaving use Obeys, Split, any_exit, starts_copied };
ghost { from RattleLanguage.Syntax use skip, ◌⨾◌ };

use super::shapes::{Measured, PLAIN, Shape, is_compound, split_first};
use mir::{Body, Statement};

#[derive(Drop)]
pub struct Cursor<'b> {
    pub body: Body<'b>,
    shapes: &'b [Shape],
}

impl<'b> Cursor<'b> {
    pub fn new(body: Body<'b>, shapes: &'b [Shape]) -> Self
        ensures body { result.body ≡ body }
        ensures shapes { result.shapes.now ≡ shapes.now }
    {
        Cursor { body, shapes }
    }

    pub fn empty() -> Self
        ensures { body_of result.body ≡ skip }
    {
        Cursor {
            body: Body::empty(),
            shapes: &[],
        }
    }

    /// For the first of some arms. It also gives the shapes of the others.
    pub fn of_arm(body: Body<'b>, shapes: &'b [Shape]) -> (Self, &'b [Shape])
        requires { Split shapes.now }
        ensures body { result.0.body ≡ body }
        ensures shapes {
            (split : Split shapes.now) × (result.0.shapes.now ≡ split.inside)
            × (result.1.now ≡ split.after)
        }
    {
        let (arm, others) = split_first(shapes);
        (Cursor::new(body, arm.inside), others)
    }

    pub fn copy(&self) -> Cursor<'b>
        ensures body { result.body ≡ self.now.body }
        ensures shapes { result.shapes.now ≡ self.now.shapes.now }
    {
        Cursor {
            body: self.body.clone(),
            shapes: self.shapes,
        }
    }

    /// Whether the next branch is to be copied into the statement before the cursor.
    pub fn starts_copied(&self) -> bool
        ensures { result ≡ starts_copied self.now.shapes.now }
    {
        !self.shapes.is_empty() && self.shapes[0].is_copied
    }

    #[inline]
    pub fn next(&mut self) -> Option<(Statement<'b>, Measured<'b>)>
        requires { Follows any_exit self.old }
        ensures { TakesNext self.old result self.new }
    {
        let statement = self.body.next()?;
        let shapes = self.shapes_of(&statement);
        Some((statement, shapes))
    }

    /// The shapes of the statement just taken from the body. A leaf has none, so it gets a plain one.
    #[inline]
    pub fn shapes_of(&mut self, statement: &Statement<'b>) -> Measured<'b>
        requires {
            Obeys any_exit (statement_of statement.now ⨾ body_of self.old.body) self.old.shapes.now
        }
        ensures {
            (whole : _)
            → body_of whole ≡ (statement_of statement.now ⨾ body_of self.old.body)
            → Takes (record self.old { body = whole }) (statement_of statement.now) result self.new
        }
    {
        if !is_compound(statement) {
            return Measured {
                own: PLAIN,
                inside: &[],
            };
        }
        let (first, after) = split_first(self.shapes);
        self.shapes = after;
        first
    }

    pub fn take(&mut self) -> (Statement<'b>, Measured<'b>)
        requires more { body_of self.old.body ≢ skip }
        requires shapes { Follows any_exit self.old }
        ensures { Takes self.old (statement_of result.0) result.1 self.new }
    {
        self.next().unwrap()
    }
}
