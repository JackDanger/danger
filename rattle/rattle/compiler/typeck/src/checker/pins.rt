// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `&pin const T` and pinned slices, which are each a `PinRef` around a plain reference.
//!
//! No program can name the field. Elaboration treats what it points to as a pinned place.

ghost { from Rattle.typeck.specs.Ids use Builds, Grows, HasAnyTy, HasExpr, HasTy, Makes };
ghost { from RattleLemmas.Options use IfSome };

use super::Checker;
use super::coercions::lent_as;
use crate::{Callee, Error, Expr, ExprKind};
use base::Span;
use types::{Access, Head, LangItem, Ty};

impl Checker<'_> {
    /// The type of the reference in a `PinRef`.
    #[inline(always)]
    pub(super) fn as_pin_ref(&self, ty: Ty) -> Option<Ty>
        requires { HasTy self.now.cx ty }
        ensures { HasAnyTy self.now.cx result }
    {
        match self.cx.head(ty) {
            Head::Named(id) if self.cx.lang(LangItem::PinRef) == Some(id) => Some(
                *self.cx.children(ty).first()?,
            ),
            _ => None,
        }
    }

    /// What a `&pin const` points to.
    pub(super) fn as_shared_pin(&self, ty: Ty) -> Option<Ty>
        requires { HasTy self.now.cx ty }
        ensures { HasAnyTy self.now.cx result }
    {
        match self.cx.as_reference(self.as_pin_ref(ty)?)? {
            (Access::Shared, target) => Some(target),
            _ => None,
        }
    }

    pub(super) fn pin_ref(&mut self, span: Span, reference: Ty) -> Ty
        requires { HasTy self.old.cx reference }
        ensures { Makes self.old.cx self.new.cx result }
    {
        let Some(id) = self.cx.lang(LangItem::PinRef) else {
            self.report(span, Error::MissingLangItem);
            return self.error_type();
        };
        self.cx.make(Head::Named(id), &[], &[reference])
    }

    /// The shared reference that a `PinRef` lends. Anything else is left as it is.
    #[inline]
    pub(super) fn without_pin(&mut self, expr: Expr) -> Expr
        requires { HasExpr self.old.cx expr }
        ensures { Builds self.old.cx self.new.cx result }
    {
        let Some(ty) = self.as_pin_ref(self.cx.ty(expr)) else {
            return expr;
        };
        let span = self.cx.span(expr);
        let reference = self.cx.add(ExprKind::Field(expr, 0), ty, span);
        if self.cx.head(ty) == Head::Reference(Access::Shared) {
            return reference;
        }
        if self.cx.as_slice(ty).is_some()
            && let Some(lent) = self.lend(span, reference, Access::Shared)
        {
            return lent;
        }
        expr
    }

    /// `*slice`, for a pinned one.
    pub(super) fn pinned_elements(&mut self, slice: Expr) -> Option<Expr>
        requires { HasExpr self.old.cx slice }
        ensures { Grows self.old.cx self.new.cx × IfSome result (HasExpr self.new.cx) }
    {
        let (ty, span) = (self.as_pin_ref(self.cx.ty(slice))?, self.cx.span(slice));
        self.cx.as_slice(ty)?;
        Some(self.cx.add(ExprKind::Field(slice, 0), ty, span))
    }

    /// `&pin mut place` or `&pin const place`, for an unsized one. `access` is the plain reference's.
    pub(super) fn pin_elements(&mut self, span: Span, access: Access, place: Expr) -> Option<Expr>
        requires { HasExpr self.old.cx place }
        ensures { Grows self.old.cx self.new.cx × IfSome result (HasExpr self.new.cx) }
    {
        if let ExprKind::Field(slice, _) = self.cx.kind(place)
            && self.as_pin_ref(self.cx.ty(slice)).is_some()
        {
            return self.pin_again(span, access, slice);
        }
        if access == Access::Shared {
            return None;
        }

        let lent = self.lend(span, place, access)?;
        let (_, element) = self.cx.as_slice(self.cx.ty(lent))?;
        let (function, unpin) = (
            self.cx.lang(LangItem::PinSlice)?,
            self.cx.lang(LangItem::Unpin)?,
        );
        let witness = self.require_trait(span, unpin, &[element]);
        let callee = Callee::Item(function, self.cx.add_types(&[element, witness]));
        let operands = self.cx.add_exprs(&[lent]);
        let ty = self.pin_ref(span, self.cx.ty(lent));
        Some(self.cx.add(ExprKind::Call(callee, operands), ty, span))
    }

    /// A pinned slice of what a pinned reference to a slice or an array points to.
    fn pin_again(&mut self, span: Span, access: Access, pinned: Expr) -> Option<Expr>
        requires { HasExpr self.old.cx pinned }
        ensures { Grows self.old.cx self.new.cx × IfSome result (HasExpr self.new.cx) }
    {
        let slice = if let Some(reference) = self.as_pin_ref(self.cx.ty(pinned))
            && let Some((owner, element)) = self.cx.as_wide(reference)
        {
            let ty = self.wide_type(lent_as(owner, access)?, element)?;
            self.cx.add(ExprKind::Reborrow(pinned), ty, span)
        } else {
            self.slice_of_pinned_array(span, access, pinned)?
        };
        let ty = self.pin_ref(span, self.cx.ty(slice));
        let fields = self.cx.add_fields(&[(0, slice)]);
        Some(self.cx.add(ExprKind::Construct(0, fields), ty, span))
    }

    fn slice_of_pinned_array(&mut self, span: Span, access: Access, pinned: Expr) -> Option<Expr>
        requires { HasExpr self.old.cx pinned }
        ensures { Grows self.old.cx self.new.cx × IfSome result (HasExpr self.new.cx) }
    {
        let from = self.cx.ty(pinned);
        let through = match (self.cx.head(from), access) {
            (Head::Reference(Access::Pinned), Access::Unique) => Access::Pinned,
            (Head::Reference(Access::Pinned), _) => Access::Shared,
            (_, Access::Shared) if self.as_shared_pin(from).is_some() => Access::Shared,
            _ => return None,
        };
        let array = self.autoderef(pinned)?;
        self.head(self.cx.ty(array));
        let (element, length) = self.cx.as_array(self.cx.ty(array))?;
        let ty = self.wide_type(lent_as(LangItem::MutSlice, access)?, element)?;
        let thin = self.borrow(through, array);
        Some(self.cx.add(ExprKind::ToSlice(thin, length), ty, span))
    }

    /// `&pin const place`. Only its type tells it from `&place`.
    pub(super) fn pin_shared(&mut self, span: Span, place: Expr) -> Expr
        requires { HasExpr self.old.cx place }
        ensures { Builds self.old.cx self.new.cx result }
    {
        let reference = self.cx.reference(Access::Shared, self.cx.ty(place));
        let ty = self.pin_ref(span, reference);
        self.cx
            .add(ExprKind::Borrow(Access::Shared, place), ty, span)
    }

    /// The coercions from a pinned reference to a `&pin const` or to a pinned slice.
    pub(super) fn to_pin_ref(&mut self, expr: Expr, to: Ty) -> Option<Expr>
        requires { HasExpr self.old.cx expr × HasTy self.old.cx to }
        ensures { Grows self.old.cx self.new.cx × IfSome result (HasExpr self.new.cx) }
    {
        let span = self.cx.span(expr);
        if let Some((access, _)) = self.cx.as_slice(self.as_pin_ref(to)?) {
            let slice = self.pin_again(span, access, expr)?;
            self.expect(span, self.cx.ty(slice), to);
            return Some(slice);
        }

        let target = self.as_shared_pin(to)?;
        let (Access::Pinned, pointee) = self.cx.as_reference(self.cx.ty(expr))? else {
            return None;
        };
        self.expect(span, pointee, target);
        let place = self.pointee(expr, pointee);
        Some(self.pin_shared(span, place))
    }
}

pub(super) fn is_shared_pin(written: syntax::Access) -> bool {
    written.is_pinned() && !written.is_mutable()
}
