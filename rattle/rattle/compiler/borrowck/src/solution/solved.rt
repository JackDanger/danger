// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A solution beside the body that it is for.

ghost { from Rattle.body.specs.Ranges use HasPoint, HasVariable, points_of, variables_of };
ghost { from Rattle.body.specs.Reading use read };
ghost { from RattleLemmas.Options use IfSome };

use super::{LocalLifetime, Moment, Origin, Solution, Statement};
use base::Id;
use body::{Point, Ranged, Variable};

/// Its readers take a proof that the point or the variable is the body's.
#[derive(Clone, Copy)]
pub struct Solved<'a> {
    function: Ranged<'a>,
    solution: &'a Solution,
    ghost has_points: { points_of (read function) ≤ length solution.now.statements },
    ghost has_variables: { variables_of (read function) ≤ length solution.now.variables },
}

impl<'a> Solved<'a> {
    /// `None` if the solution is for a body of another size.
    pub fn new(function: Ranged<'a>, solution: &'a Solution) -> Option<Self>
        ensures { IfSome result λ it. read it.function ≡ read function }
    {
        if solution.statements.len() != function.on_cancel().end().index()
            || solution.variables.len() != function.variable_count()
        {
            return None;
        }
        Some(Solved { function, solution })
    }

    #[inline]
    pub fn function(self) -> Ranged<'a>
        ensures { read result ≡ read self.function }
    {
        self.function
    }

    /// For a loop, this is its head.
    #[inline]
    pub fn before(self, point: Point) -> Moment
        requires { HasPoint (read self.function) point }
    {
        self.statement(point).before
    }

    /// When a statement sets its variable.
    #[inline]
    pub fn during(self, point: Point) -> Moment
        requires { HasPoint (read self.function) point }
    {
        self.statement(point).during
    }

    /// A branch's paths have joined there.
    #[inline]
    pub fn after(self, point: Point) -> Moment
        requires { HasPoint (read self.function) point }
    {
        self.statement(point).after
    }

    /// The callee's lifetime parameters, and then the free lifetimes in each of its type arguments.
    #[inline]
    pub fn origins_of_call(self, call: Point) -> &'a [Origin]
        requires { HasPoint (read self.function) call }
    {
        self.statement(call).callee.as_slice()
    }

    /// There is none if the borrow lasts past the return, or is behind a `&` or a raw pointer.
    pub fn loan_at(self, borrow: Point) -> Option<LocalLifetime>
        requires { HasPoint (read self.function) borrow }
    {
        let loan = self.statement(borrow).loan?;
        if self.solution.is_given_to_caller(loan, self.before(borrow)) {
            None
        } else {
            Some(loan)
        }
    }

    /// The free lifetimes in its type, outermost first. A parameter has none, since the signature
    /// gives them.
    #[inline]
    pub fn origins_of(self, variable: Variable) -> &'a [Origin]
        requires { HasVariable (read self.function) variable }
    {
        self.solution
            .variables
            .at(Id::new(variable.index()))
            .0
            .as_slice()
    }

    /// For a variable whose type has a lifetime.
    pub fn is_used_later(self, variable: Variable, moment: Moment) -> bool
        requires { HasVariable (read self.function) variable }
    {
        match self.solution.variables.at(Id::new(variable.index())).1 {
            Some(steps) => self.solution.includes(steps, moment),
            None => true,
        }
    }

    #[inline]
    fn statement(self, point: Point) -> &'a Statement
        requires { HasPoint (read self.function) point }
    {
        self.solution.statements.at(Id::new(point.index()))
    }
}
