// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Compound assignments.

ghost { from Rattle.elaborate.specs.Internal.Scheduling use IsSettled, Settles };
ghost { from Rattle.elaborate.specs.Internal.Walking use Has, HasExpr, IsReady };

use crate::op::{Op, Rvalue};
use crate::place::Place;
use crate::walk::task::Task;
use crate::walk::tasks::{Tasks, then};
use crate::walk::{Need, Walk};
use base::Span;
use typeck::{Expr, ExprKind};

impl<'a> Walk<'a> {
    /// The value comes first, and then the place, unless that is reserved.
    pub(crate) fn start_compound_assignment(
        &mut self,
        todo: &mut Tasks<'a>,
        span: Span,
        op: typeck::BinaryOp,
        target: Expr,
        source: Expr,
    )
        requires known { IsReady self.old × HasExpr self.old target × HasExpr self.old source }
        requires todo { IsSettled self.old todo.old }
        ensures { Settles self.old self.new todo.new }
    {
        if let ExprKind::Deref(borrow) = self.tree.kind(target)
            && let ExprKind::Reserve(place) = self.tree.kind(borrow)
        {
            return then!(self, todo, after self.place(todo, place, Need::Write), [
                Task::ReserveTarget(span, op, target, borrow, source)
            ]);
        }

        if self.is_lent(source) {
            return then!(
                self,
                todo,
                [
                    Task::Place(source, Need::Read),
                    Task::CopyLent(self.tree.span(source)),
                    Task::Place(target, Need::Write),
                    Task::CompoundAssignment(span, op, target, source),
                    Task::EndLoan(span),
                ]
            );
        }

        match self.start_operand(source, false) {
            Ok(value) if let Some(place) = self.short_path(target) => {
                self.compound_assignment(span, op, target, place, source, value)
            }
            Ok(value) => {
                todo.push(self, Task::CompoundAssignment(span, op, target, source));
                todo.give_value(self, value);
                self.place(todo, target, Need::Write);
            }
            Err(rest) => then!(self, todo, after self.finish_operand(todo, source, rest), [
                Task::Place(target, Need::Write),
                Task::CompoundAssignment(span, op, target, source),
            ]),
        }
    }

    /// The value may read the place that `borrow` lends, as a method's argument may read its receiver.
    pub(crate) fn reserve_target(
        &mut self,
        todo: &mut Tasks<'a>,
        span: Span,
        op: typeck::BinaryOp,
        target: Expr,
        borrow: Expr,
        source: Expr,
        place: Place,
    )
        requires place { Has self.old place }
        requires known {
            IsReady self.old
            × HasExpr self.old target
            × HasExpr self.old borrow
            × HasExpr self.old source
        }
        requires todo { IsSettled self.old todo.old }
        ensures { Settles self.old self.new todo.new }
    {
        let (reserved, reference) = self.reserve_during(borrow, place, source);
        let holder = self.temporary(span, self.tree.ty(borrow));
        then!(
            self,
            todo,
            [
                Task::Place(source, Need::Read),
                Task::CopyLent(self.tree.span(source)),
                Task::Arguments(reserved, &[]),
                Task::Push(span, Op::Assign(holder, Rvalue::Value(reference))),
                Task::Holder(holder),
                Task::Deref(self.tree.ty(target)),
                Task::CompoundAssignment(span, op, target, source),
                Task::EndLoan(span),
            ]
        );
    }
}
