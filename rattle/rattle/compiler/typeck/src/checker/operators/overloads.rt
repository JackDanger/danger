// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Operators on types other than scalars, which call a trait's method.

ghost {
  from Rattle.typeck.specs.Ids use
    Builds, Grows, HasAnyTy, HasExpr, HasTrait, HasTy, HasTys, Makes, NamesTrait
};
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Quantifiers use All };

use crate::checker::Checker;
use crate::{Error, Expr, ExprKind};
use base::{ItemId, Span};
use types::{Access, Head, LangItem, Ty, UnknownKind};

impl Checker<'_> {
    #[inline]
    pub(crate) fn is_overloaded(&mut self, operand: Expr) -> bool
        requires { HasExpr self.old.cx operand }
        ensures { Grows self.old.cx self.new.cx }
    {
        let ty = self.cx.ty(operand);
        if self.cx.unknown_kind(ty) == Some(UnknownKind::Any) {
            self.solve();
        }
        self.needs_trait(operand)
    }

    /// The same, as far as is known.
    #[inline]
    pub(crate) fn needs_trait(&self, operand: Expr) -> bool
        requires { HasExpr self.now.cx operand }
    {
        matches!(
            self.cx.head(self.cx.ty(operand)),
            Head::Named(_) | Head::Parameter(_) | Head::Part(_) | Head::Reference(_)
        )
    }

    /// What the right operand is coerced to.
    pub(crate) fn sole_operand(&mut self, lang: Option<LangItem>, left: Expr) -> Option<Ty>
        requires { HasExpr self.old.cx left × IfSome lang NamesTrait }
        ensures { Grows self.old.cx self.new.cx × HasAnyTy self.new.cx result }
    {
        let trait_id = self.cx.lang(lang?)?;
        Some(self.deduced_operand(trait_id, self.cx.ty(left)))
    }

    /// The trait's argument. It stays unknown unless just one impl or bound could give the type this trait.
    pub(crate) fn deduced_operand(&mut self, trait_id: ItemId, ty: Ty) -> Ty
        requires { HasTrait self.old.cx trait_id × HasTy self.old.cx ty }
        ensures { Makes self.old.cx self.new.cx result }
    {
        let other = self.fresh();
        let bound = self.cx.bound(trait_id, true, &[ty, other]);
        // In a named impl of this trait, the operand may be meant for the name.
        if !self.cx.scope().is_in_name_of(trait_id) {
            self.cx.deduce(bound);
        }
        other
    }

    /// A method's operand is coerced to what the only impl takes, so that has to be known first.
    pub(crate) fn deduce_arguments(&mut self, trait_id: ItemId, arguments: &[Ty])
        requires { HasTrait self.old.cx trait_id × HasTys self.old.cx arguments.now }
        ensures { Grows self.old.cx self.new.cx }
    {
        // A trait's parameters are `Self`, its arguments and its witness.
        let count = self.cx.item(trait_id).generics().parameters().len();
        if count > 2
            && let Some(given) = arguments.get(..count - 1)
        {
            let bound = self.cx.bound(trait_id, true, given);
            if !self.may_mean_other_trait(bound) {
                self.cx.deduce(bound);
            }
        }
    }

    /// Arithmetic reads a number through a `&`.
    #[inline]
    pub(crate) fn number_behind(&mut self, operand: Expr) -> Expr
        requires { HasExpr self.old.cx operand }
        ensures { Builds self.old.cx self.new.cx result }
    {
        let Some(pointee) = self.borrowed_number(operand) else {
            return operand;
        };
        let number = self.pointee(operand, pointee);
        self.cx.add_coercion(number, operand);
        number
    }

    /// The type of the number that the operand is a `&` to.
    #[inline]
    pub(crate) fn borrowed_number(&self, operand: Expr) -> Option<Ty>
        requires { HasExpr self.now.cx operand }
        ensures { HasAnyTy self.now.cx result }
    {
        let Some((Access::Shared, pointee)) = self.cx.as_reference(self.cx.ty(operand)) else {
            return None;
        };

        let is_literal = matches!(
            self.cx.unknown_kind(pointee),
            Some(UnknownKind::Integer | UnknownKind::Float)
        );
        if is_literal || matches!(self.cx.head(pointee), Head::Scalar(_)) {
            Some(pointee)
        } else {
            None
        }
    }

    /// Calls the first method of a trait that the compiler knows, given `Self` and the trait's arguments.
    pub(crate) fn call_trait(
        &mut self,
        span: Span,
        lang: LangItem,
        given: &[Ty],
        operands: &[Expr],
    ) -> Expr
        requires {
            HasTys self.old.cx given.now × All (HasExpr self.old.cx) operands.now × NamesTrait lang
        }
        ensures { Builds self.old.cx self.new.cx result }
    {
        let call = self.trait_call(span, lang, given, operands);
        self.solve();
        call
    }

    /// The same, but it leaves the call's goals pending.
    pub(crate) fn trait_call(
        &mut self,
        span: Span,
        lang: LangItem,
        given: &[Ty],
        operands: &[Expr],
    ) -> Expr
        requires {
            HasTys self.old.cx given.now × All (HasExpr self.old.cx) operands.now × NamesTrait lang
        }
        ensures { Builds self.old.cx self.new.cx result }
    {
        let Some(trait_id) = self.cx.lang(lang) else {
            return self.reject(span, Error::MissingLangItem);
        };
        let Some((callee, signature)) = self.trait_method(span, trait_id, given) else {
            return self.reject(span, Error::MissingLangItem);
        };
        let Some(&result) = signature.as_slice().first() else {
            return self.reject(span, Error::MissingLangItem);
        };

        let run = self.cx.add_exprs(operands);
        self.cx.add(ExprKind::Call(callee, run), result, span)
    }
}
