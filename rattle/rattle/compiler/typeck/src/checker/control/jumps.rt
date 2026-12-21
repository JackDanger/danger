// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `break`, `continue` and `return`.

ghost { from Rattle.typeck.specs.Forms use Continues };
ghost { from Rattle.typeck.specs.Ids use Builds, HasError, HasExpr, HasLabel, HasTy };
ghost { from RattleLemmas.Results use IfErr, IfOk };

use super::Source;
use crate::checker::Checker;
use crate::checker::steps::{Rest, Step, done};
use crate::context::Target;
use crate::{Error, Expr, ExprKind, Label};
use base::Span;
use syntax::Ident;
use types::Ty;

impl<'src> Checker<'src> {
    fn find_target(&self, written: Option<Ident<'src>>) -> Result<Label, Error>
        ensures { IfOk result (HasLabel self.now.cx) × IfErr result (HasError self.now.cx) }
    {
        let mut next = self.cx.frame().innermost;
        'targets: while let Some(label) = next {
            let target = self.cx.target(label);
            let is_meant = match written {
                Some(ident) => self.spells(label.name(), ident),
                None if !target.needs_label => true,
                None => return Err(Error::UnlabeledJump),
            };
            if is_meant {
                return Ok(label);
            }
            next = target.outer;
        }
        Err(if written.is_some() {
            Error::UnknownLabel
        } else {
            Error::OutsideLoop
        })
    }

    pub(crate) fn break_to(
        &mut self,
        span: Span,
        written: Option<Ident<'src>>,
        source: Option<Source<'src>>,
    ) -> Step
        ensures { Continues self.old.cx self.new.cx result }
    {
        let label = match self.find_target(written) {
            Ok(found) => found,
            Err(error) => return done(self.reject(span, error)),
        };

        let target = self.cx.target(label);
        self.cx.set_target(
            label,
            Target {
                is_reached: true,
                ..target
            },
        );
        let value = match (source, target.ty) {
            (Some(expr), Some(ty)) => return self.coerced(expr, ty, Rest::Break(span, label)),
            (Some(_), None) => return done(self.reject(span, Error::BreakWithValue)),
            (None, Some(ty)) => self.coerced_unit(span, ty),
            (None, None) => self.unit(span),
        };
        done(self.break_with(span, label, value))
    }

    pub(crate) fn break_with(&mut self, span: Span, label: Label, value: Expr) -> Expr
        requires { HasExpr self.old.cx value }
        ensures { Builds self.old.cx self.new.cx result }
    {
        self.cx
            .add(ExprKind::Break(label, value), self.cx.never(), span)
    }

    pub(crate) fn continue_to(&mut self, span: Span, written: Option<Ident<'src>>) -> Expr
        ensures { Builds self.old.cx self.new.cx result }
    {
        match self.find_target(written) {
            Ok(label) if self.cx.target(label).is_loop => self
                .cx
                .add(ExprKind::Continue(label), self.cx.never(), span),
            Ok(_) => self.reject(span, Error::OutsideLoop),
            Err(error) => self.reject(span, error),
        }
    }

    pub(crate) fn return_value(&mut self, span: Span, source: Option<Source<'src>>) -> Step
        ensures { Continues self.old.cx self.new.cx result }
    {
        let ty = self.cx.frame().result;
        let Some(expr) = source else {
            let value = self.coerced_unit(span, ty);
            return done(self.return_checked(span, value));
        };
        self.coerced(expr, ty, Rest::Return(span))
    }

    pub(crate) fn return_checked(&mut self, span: Span, value: Expr) -> Expr
        requires { HasExpr self.old.cx value }
        ensures { Builds self.old.cx self.new.cx result }
    {
        let frame = self.cx.frame();
        if !frame.may_return {
            return self.reject(span, Error::MisplacedReturn);
        }
        let value = match frame.written_result {
            Some(written) => self.with_lifetimes_of(value, written),
            None => value,
        };
        let kind = match frame.returns_to {
            Some(label) => ExprKind::Break(label, value),
            None => ExprKind::Return(value),
        };
        self.cx.add(kind, self.cx.never(), span)
    }

    fn coerced_unit(&mut self, span: Span, ty: Ty) -> Expr
        requires { HasTy self.old.cx ty }
        ensures { Builds self.old.cx self.new.cx result }
    {
        let value = self.unit(span);
        self.coerce(value, ty)
    }
}
