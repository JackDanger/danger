// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An operator waits until its operands' types show whether it is built in.

ghost { from Rattle.typeck.specs.Forms use HasApplied };
ghost { from Rattle.typeck.specs.Ids use Builds, Grows, HasExpr };
ghost { from RattleLemmas.Options use IfSome };

use super::{Applied, Operation, built_in};
use crate::checker::Checker;
use crate::{BinaryOp, Expr, ExprKind};
use base::Span;

impl Checker<'_> {
    /// The left operand may have turned out to be overloaded while the right one was checked.
    #[inline]
    pub(super) fn is_undecided(&mut self, left: Expr, right: Expr) -> bool
        requires { HasExpr self.old.cx left × HasExpr self.old.cx right }
        ensures { Grows self.old.cx self.new.cx }
    {
        if self.has_open_operand(left, right) {
            self.solve();
        }
        self.has_open_operand(left, right) || self.needs_trait(left)
    }

    #[inline]
    fn has_open_operand(&self, left: Expr, right: Expr) -> bool
        requires { HasExpr self.now.cx left × HasExpr self.now.cx right }
    {
        self.is_open_target(self.cx.ty(left)) || self.is_open_target(self.cx.ty(right))
    }

    /// Gives a node that holds the operator's place.
    pub(super) fn leave_undecided(&mut self, applied: Applied, right: Expr) -> Expr
        requires { HasApplied self.old.cx applied × HasExpr self.old.cx right }
        ensures { Builds self.old.cx self.new.cx result }
    {
        let (kind, ty) = if applied.is_assignment {
            (
                ExprKind::Assign(Some(applied.op), applied.written, right),
                self.cx.unit(),
            )
        } else {
            (
                ExprKind::Binary(applied.op, applied.written, right),
                self.fresh(),
            )
        };
        self.undecided.push(self.cx.len());
        let id = self.stuck_operators.add();
        self.stuck_operators.wake(id);
        self.cx.add(kind, ty, applied.span)
    }

    /// Returns whether any was decided.
    pub(crate) fn decide_operators(&mut self) -> bool
        ensures { Grows self.old.cx self.new.cx }
    {
        let (mut start, mut has_decided) = (0, false);
        while let Some(id) = self.stuck_operators.next_awake(&self.cx, start) {
            if self.decide_or_sleep(id) {
                has_decided = true;
            }
            start = id.saturating_add(1);
        }
        has_decided
    }

    fn decide_or_sleep(&mut self, id: usize) -> bool
        ensures { Grows self.old.cx self.new.cx }
    {
        let Some(node) = self.undecided_at(id) else {
            return false;
        };
        if self.decide(node) {
            self.stuck_operators.finish(id);
            return true;
        }
        if let ExprKind::Binary(_, left, right) | ExprKind::Assign(_, left, right) = self
            .cx
            .kind(node)
        {
            let unknowns = self.unknowns_in(self.cx.ty(left), self.cx.ty(right));
            self.stuck_operators
                .wait_for(&self.cx, id, unknowns.as_slice());
        }
        false
    }

    pub(crate) fn undecided_at(&self, id: usize) -> Option<Expr>
        ensures { IfSome result (HasExpr self.now.cx) }
    {
        let &index = self.undecided.get(id)?;
        if index < self.cx.len() && !self.stuck_operators.is_done(id) {
            Some(self.cx.nth(index))
        } else {
            None
        }
    }

    /// An operand that nothing else has decided gets the other's type.
    pub(crate) fn default_operands(&mut self)
        ensures { Grows self.old.cx self.new.cx }
    {
        let all = self.undecided.clone();
        for &index in &all {
            if index < self.cx.len() {
                self.default_operand(self.cx.nth(index));
            }
        }
    }

    fn default_operand(&mut self, node: Expr)
        requires { HasExpr self.old.cx node }
        ensures { Grows self.old.cx self.new.cx }
    {
        let (ExprKind::Binary(_, left, right) | ExprKind::Assign(_, left, right)) = self
            .cx
            .kind(node)
        else {
            return;
        };
        let left_ty = self.borrowed_number(left).unwrap_or(self.cx.ty(left));
        let right_ty = self.borrowed_number(right).unwrap_or(self.cx.ty(right));
        self.cx.unify(left_ty, right_ty);
        self.solve();
    }

    /// Returns false if the operator still has to wait.
    fn decide(&mut self, node: Expr) -> bool
        requires { HasExpr self.old.cx node }
        ensures { Grows self.old.cx self.new.cx }
    {
        let (op, is_assignment, written, right) = match self.cx.kind(node) {
            ExprKind::Binary(op, left, right) => (op, false, left, right),
            ExprKind::Assign(Some(op), place, value) => (op, true, place, value),
            _ => return true,
        };
        let is_left_enough = self.needs_trait(written)
            && self.borrowed_number(written).is_none()
            && !self.is_open_target(self.cx.ty(written));
        if !is_left_enough && self.has_open_operand(written, right) {
            return false;
        }

        // Linking these numbers any sooner would let one of them find another method.
        let (is_left_open, is_right_open) = (
            self.is_open_number(written),
            self.is_open_number(right),
        );
        let is_open = if matches!(op, BinaryOp::Shl | BinaryOp::Shr) {
            is_left_open || is_right_open
        } else {
            is_left_open && is_right_open
        };
        if is_open && !is_left_enough && !self.needs_trait(right) && !self.is_finishing {
            return false;
        }

        let left = if is_assignment {
            written
        } else {
            self.number_behind(written)
        };
        let applied = Applied {
            span: self.cx.span(node),
            op,
            is_assignment,
            written,
            left,
        };
        let decided = self.decided(applied, right);
        self.cx.set_kind(node, ExprKind::Value(decided));
        self.expect(applied.span, self.cx.ty(decided), self.cx.ty(node));
        true
    }

    fn is_open_number(&self, operand: Expr) -> bool
        requires { HasExpr self.now.cx operand }
    {
        let ty = self.borrowed_number(operand).unwrap_or(self.cx.ty(operand));
        self.cx.unknown_kind(ty).is_some()
    }

    /// An operator that waits has no goal, but a guess might still give its operands their types.
    pub(crate) fn first_contested_operator(&self) -> Option<Span> {
        for &index in &self.undecided {
            if index < self.cx.len() && self.is_contested_operator(self.cx.nth(index)) {
                return Some(self.cx.span(self.cx.nth(index)));
            }
        }
        None
    }

    fn is_contested_operator(&self, node: Expr) -> bool
        requires { HasExpr self.now.cx node }
    {
        let lang = match self.cx.kind(node) {
            ExprKind::Binary(op, ..) => op.plain_trait(),
            ExprKind::Assign(Some(op), ..) => op.assigning_trait(),
            _ => None,
        };
        if let Some(it) = lang
            && let Some(trait_id) = self.cx.lang(it)
        {
            return self.cx.leads_to_contest(trait_id, true);
        }
        false
    }

    /// Like `after_plain_right`, but it solves nothing, since it is a step of solving.
    fn decided(&mut self, applied: Applied, written: Expr) -> Expr
        requires { HasApplied self.old.cx applied × HasExpr self.old.cx written }
        ensures { Builds self.old.cx self.new.cx result }
    {
        let right = self.number_behind(written);
        if self.needs_trait(applied.left) || self.needs_trait(right) {
            return self.apply_operator(applied, Operation::ByTrait, written);
        }

        if !applied.is_shift() {
            self.expect(
                self.cx.span(right),
                self.cx.ty(right),
                self.cx.ty(applied.left),
            );
        }
        self.apply_operator(applied, built_in(right, written), right)
    }
}
