// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Places that are found without a task.

ghost { from Rattle.elaborate.specs.Internal.Walking use HasAny, HasExpr, IsReady, Keeps };

use crate::place::{Place, Step};
use crate::walk::Walk;
use limits::SHORT_PATH_STEPS;
use typeck::{Expr, ExprKind};

impl Walk<'_> {
    /// The place of a variable, or one that only fields and pointers lead to. It needs no task.
    pub(crate) fn short_path(&mut self, expr: Expr) -> Option<Place>
        requires known { IsReady self.old × HasExpr self.old expr }
        ensures keeps { Keeps self.old self.new }
        ensures has { HasAny self.new result }
    {
        // Most places are `x`, `*x`, `x.a` or `(*x).a`.
        if let ExprKind::Field(base, index) = self.tree.kind(expr) {
            if let Some(whole) = self.variable_or_pointee(base) {
                return Some(self.field(whole, 0, index, self.tree.ty(expr)));
            }
        } else if let Some(place) = self.variable_or_pointee(expr) {
            return Some(place);
        }
        if self.is_short_path(expr) {
            self.path_place(expr)
        } else {
            None
        }
    }

    fn variable_or_pointee(&mut self, expr: Expr) -> Option<Place>
        requires known { IsReady self.old × HasExpr self.old expr }
        ensures keeps { Keeps self.old self.new }
        ensures has { HasAny self.new result }
    {
        match self.tree.kind(expr) {
            ExprKind::Variable(variable) => Some(self.mention(
                variable,
                self.tree.span(expr).start(),
            )),
            ExprKind::Deref(base) if let ExprKind::Variable(variable) = self.tree.kind(base) => {
                let pointer = self.mention(variable, self.tree.span(base).start());
                Some(self.step(pointer, Step::Deref, self.tree.ty(expr)))
            }
            _ => None,
        }
    }

    /// Only a few steps are followed, so that a long path isn't searched from each of its parts.
    fn is_short_path(&self, expr: Expr) -> bool
        requires known { IsReady self.now × HasExpr self.now expr }
    {
        let mut kind = self.tree.kind(expr);
        for _ in 0..SHORT_PATH_STEPS {
            let (ExprKind::Field(base, _) | ExprKind::Deref(base)) = kind else {
                break;
            };
            kind = self.tree.kind(base);
        }
        matches!(kind, ExprKind::Variable(_))
    }
}
