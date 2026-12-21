// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A list, text or a path can equal several types. So `x == "a"` gives `x` a type only if nothing else
//! in the body does.

ghost { from Rattle.typeck.specs.Ids use Builds, Grows, HasExpr, HasOperand };

use crate::checker::Checker;
use crate::checker::slices::Operand;
use crate::{BinaryOp, Expr, ExprKind};
use base::Span;

impl Checker<'_> {
    /// It waits only if the right operand's type is known, so that nothing else has to wait for it.
    #[inline]
    pub(super) fn comparison_has_to_wait(
        &mut self,
        op: BinaryOp,
        left: Operand,
        right: Operand,
    ) -> bool
        requires { HasOperand self.old.cx left × HasOperand self.old.cx right }
        ensures { Grows self.old.cx self.new.cx }
    {
        if !self.cx.settings().loose_comparisons
            || !matches!(op, BinaryOp::Eq | BinaryOp::Ne)
            || right.is_unsized
            || !self.is_open_target(self.cx.ty(left.expr))
        {
            return false;
        }

        self.solve();
        if !self.is_open_target(self.cx.ty(left.expr))
            || self.cx.has_unknown(self.cx.ty(right.expr))
        {
            return false;
        }
        let compared = self.less_reference(right.expr);
        self.is_sequence(compared) || self.is_like_path(self.cx.ty(compared))
    }

    /// Gives a node that holds the comparison's place.
    pub(super) fn compare_later(
        &mut self,
        span: Span,
        op: BinaryOp,
        left: Expr,
        right: Expr,
    ) -> Expr
        requires { HasExpr self.old.cx left × HasExpr self.old.cx right }
        ensures { Builds self.old.cx self.new.cx result }
    {
        self.late_comparisons.push(self.cx.len());
        self.cx
            .add(ExprKind::Binary(op, left, right), self.cx.boolean(), span)
    }

    pub(crate) fn settle_comparisons(&mut self)
        ensures { Grows self.old.cx self.new.cx }
    {
        while let Some(index) = self.late_comparisons.pop() {
            if index < self.cx.len() {
                self.settle_comparison(self.cx.nth(index));
            }
        }
    }

    fn settle_comparison(&mut self, node: Expr)
        requires { HasExpr self.old.cx node }
        ensures { Grows self.old.cx self.new.cx }
    {
        let ExprKind::Binary(op, left, right) = self.cx.kind(node) else {
            return;
        };
        let span = self.cx.span(node);
        let answer = self.compare_now(span, op, Operand::sized(left), Operand::sized(right));
        self.cx.set_kind(node, ExprKind::Value(answer));
        self.solve();
    }
}
