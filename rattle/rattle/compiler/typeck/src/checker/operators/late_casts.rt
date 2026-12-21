// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A cast waits until the body has shown both of its types.

ghost { from Rattle.typeck.specs.Ids use Builds, Grows, HasAnyTy, HasExpr, HasTy };

use crate::checker::Checker;
use crate::{Expr, ExprKind};
use base::Span;
use types::{Head, Ty, UnknownKind};

impl Checker<'_> {
    /// A `*const _` may point to an array or to its element. A `&_` doesn't wait for an expected type,
    /// as it can only coerce to a slice or a `dyn`.
    pub(super) fn cast_has_to_wait(&mut self, from: Ty, to: Ty, expected: Option<Ty>) -> bool
        requires { HasTy self.old.cx from × HasTy self.old.cx to × HasAnyTy self.old.cx expected }
        ensures { Grows self.old.cx self.new.cx }
    {
        match self.head_so_far(from) {
            Head::Error => false,
            _ if self.is_open(from) || self.is_open(to) => true,
            Head::Reference(_) if self.cx.as_pointer(to).is_some() => {
                self.holds_unknown(to) && self.refers_to_array(from)
            }
            Head::Reference(_) | Head::Named(_) => {
                self.is_open_target(to)
                    && !matches!(expected, Some(wanted) if !self.is_open_target(wanted))
            }
            _ => false,
        }
    }

    fn refers_to_array(&self, ty: Ty) -> bool
        requires { HasTy self.now.cx ty }
    {
        matches!(self.cx.as_reference(ty), Some((_, it)) if self.cx.head(it) == Head::Array)
    }

    fn is_open(&self, ty: Ty) -> bool
        requires { HasTy self.now.cx ty }
    {
        self.cx.unknown_kind(ty) == Some(UnknownKind::Any)
    }

    /// Gives a node that holds the cast's place.
    pub(super) fn cast_later(&mut self, span: Span, operand: Expr, to: Ty) -> Expr
        requires { HasExpr self.old.cx operand × HasTy self.old.cx to }
        ensures { Builds self.old.cx self.new.cx result }
    {
        self.late_casts.push(self.cx.len());
        self.cx.add(ExprKind::Cast(operand), to, span)
    }

    /// One that still lacks a type is reported as any unknown is.
    pub(crate) fn settle_casts(&mut self)
        ensures { Grows self.old.cx self.new.cx }
    {
        while self.settle_ready_casts() {
            self.solve();
        }
    }

    /// Returns whether any was settled.
    fn settle_ready_casts(&mut self) -> bool
        ensures { Grows self.old.cx self.new.cx }
    {
        let waiting = std::mem::take(&mut self.late_casts);
        for &index in &waiting {
            if index < self.cx.len() && !self.settle_cast(self.cx.nth(index)) {
                self.late_casts.push(index);
            }
        }
        self.late_casts.len() < waiting.len()
    }

    /// By now nothing else will decide a `&_`, so the operand does.
    fn settle_cast(&mut self, node: Expr) -> bool
        requires { HasExpr self.old.cx node }
        ensures { Grows self.old.cx self.new.cx }
    {
        let ExprKind::Cast(operand) = self.cx.kind(node) else {
            return true;
        };
        let to = self.cx.ty(node);
        if self.is_open(self.cx.ty(operand)) || self.is_open(to) {
            return false;
        }
        let value = self.cast_operand(self.cx.span(node), operand, to);
        self.cx.set_kind(node, ExprKind::Value(value));
        true
    }
}
