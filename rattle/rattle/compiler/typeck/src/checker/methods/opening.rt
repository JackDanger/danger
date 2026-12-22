// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Calls through a `dyn` that need a name for the type that it hides.

ghost { from Rattle.typeck.specs.Forms use Continues, HasSite };
ghost { from Rattle.typeck.specs.Ids use Grows, HasExpr, HasPick, HasTy, HasTys, Takes };
ghost { from Rattle.types.specs.Known use AreEnough };
ghost { from RattleLemmas.Options use IfSome };

use super::Pick;
use super::objects::{names_self_after, typed_bindings};
use super::pointers::{holder_of, takes_in_form};
use crate::checker::Checker;
use crate::checker::calls::Site;
use crate::checker::steps::Step;
use crate::{Callee, Error, Expr, ExprKind, Feature};
use base::Span;
use resolve::Method;
use types::{Access, Head, LangItem, Receiver, Ty};

impl<'src> Checker<'src> {
    /// It becomes a call through a bound on the hidden type.
    pub(super) fn call_opened(&mut self, site: Site<'src>, pick: Pick<'src>, types: &[Ty]) -> Step
        requires {
            HasSite self.old.cx site
            × HasPick self.old.cx pick
            × HasTys self.old.cx types.now
            × AreEnough pick.method.item.now types.now
        }
        ensures { Continues self.old.cx self.new.cx result }
    {
        if let Some(feature) = self.bars_opening(pick) {
            return self.reject_call(site, Error::Unsupported(feature));
        }
        let Some((hidden, object)) = self.open(site.span, pick) else {
            return self.call_unopened(site, pick, types);
        };
        let Some(receiver) = self.opened_receiver(site.span, pick, hidden, object) else {
            return self.reject_call(site, Error::MissingLangItem);
        };

        let ty = self.signature_at(site.span, pick, hidden, types);
        if self.is_counted_dyn(self.cx.ty(pick.receiver)) {
            if self.passes_hidden_type(site.span, ty) {
                return self.reject_call(site, Error::Unsupported(Feature::SelfThroughDyn));
            }
        } else if holder_of(&self.cx, pick.method).is_some() {
            self.expect_box(site.span, self.cx.child(ty, 1), &[hidden, object]);
        }
        let callee = Callee::Item(
            pick.method.item.id(),
            self.add_instance(pick.method.item, types),
        );
        self.apply_type(site, callee, ty, Some(receiver))
    }

    /// The error stands unless the body is checked again. A result that doesn't name `Self` keeps its
    /// type, so that one more check finds the openings of a whole chain of calls.
    fn call_unopened(&mut self, site: Site<'src>, pick: Pick<'src>, types: &[Ty]) -> Step
        requires {
            HasSite self.old.cx site
            × HasPick self.old.cx pick
            × HasTys self.old.cx types.now
            × AreEnough pick.method.item.now types.now
        }
        ensures { Continues self.old.cx self.new.cx result }
    {
        self.report(site.span, Error::AnnotationNeeded);
        let hidden = self.error_type();
        let ty = self.signature_at(site.span, pick, hidden, types);
        let callee = Callee::Item(
            pick.method.item.id(),
            self.add_instance(pick.method.item, types),
        );
        self.apply_type(site, callee, ty, Some(pick.receiver))
    }

    pub(super) fn bars_opening(&self, pick: Pick<'src>) -> Option<Feature>
        requires { HasPick self.now.cx pick }
    {
        let pointer = self.cx.ty(pick.receiver);
        let is_boxed = self.lang_of(pointer) == Some(LangItem::BoxDyn)
            || self.is_counted_dyn(pointer) && takes_in_form(&self.cx, pick.method, pointer);
        match opener(pick.method) {
            Some(lang) if lang != LangItem::OpenBox || is_boxed => self.bars_hidden_type(
                pick.self_ty,
            ),
            Some(_) => Some(Feature::OwnedSelfThroughDyn),
            None => Some(Feature::SelfThroughDyn),
        }
    }

    /// Only elaboration opens an `Rc` or an `Arc`, which is too late for an argument of the hidden type.
    fn passes_hidden_type(&self, call: Span, signature: Ty) -> bool
        requires { HasTy self.now.cx signature }
    {
        let parts = self.cx.children(signature);
        for index in 2..parts.len() {
            if self.cx.needs_opening(call, parts[index]) {
                return true;
            }
        }
        false
    }

    fn bars_hidden_type(&self, object: Ty) -> Option<Feature>
        requires { HasTy self.now.cx object }
    {
        if self.is_constant {
            Some(Feature::HiddenType)
        } else if typed_bindings(&self.cx, object) > 0 {
            Some(Feature::HiddenTypeBesideFamily)
        } else if self.names_closure(object) {
            Some(Feature::HiddenTypeBesideClosure)
        } else if !self.cx.can_open(object) {
            Some(Feature::HiddenTypeUnderBinder)
        } else {
            None
        }
    }

    /// A method's `self` has to be the box that opening gives, with its allocator.
    fn expect_box(&mut self, span: Span, declared: Ty, types: &[Ty])
        requires {
            HasTy self.old.cx declared × HasTys self.old.cx types.now × (length types.now ≡ 2)
        }
        ensures { Grows self.old.cx self.new.cx }
    {
        if let Some(id) = self.cx.lang(LangItem::OpenBox) {
            let (_, parts) = self.instantiate_function(span, id, types);
            self.expect(span, parts.as_slice()[0], declared);
        }
    }

    /// A closure's number may change when the body is checked again.
    pub(crate) fn names_closure(&self, object: Ty) -> bool
        requires { HasTy self.now.cx object }
    {
        self.any_names_closure(&[object])
    }

    pub(crate) fn any_names_closure(&self, types: &[Ty]) -> bool
        requires { HasTys self.now.cx types.now }
    {
        let is_closure =
            |part| matches!(self.cx.head(part), Head::Closure(_) | Head::AsyncBlock(_));
        !self.cx.closures().is_empty() && self.cx.any_part(types, is_closure)
    }

    /// The hidden type and the opening's own copy of the `dyn`, once the body is checked with them.
    pub(super) fn open(&mut self, call: Span, pick: Pick<'src>) -> Option<(Ty, Ty)>
        requires { HasPick self.old.cx pick }
        ensures {
            Grows self.old.cx self.new.cx
            × IfSome result (λ it. HasTy self.new.cx it.0 × HasTy self.new.cx it.1)
        }
    {
        self.solve();
        if self.cx.has_unknown(pick.self_ty) || self.cx.has_error(pick.self_ty) {
            return None;
        }
        let variable = self.fixed_variable(pick);
        self.cx.open(call, variable, pick.self_ty)
    }

    /// The name of the immutable variable that a shared receiver is. Its `dyn` always hides one type.
    pub(super) fn fixed_variable(&self, pick: Pick<'src>) -> Option<Span>
        requires { HasPick self.now.cx pick }
    {
        if self.cx.frame().is_async
            || self.lang_of(self.cx.ty(pick.receiver)) != Some(LangItem::RefDyn)
        {
            return None;
        }
        let pointer = match self.cx.kind(pick.receiver) {
            ExprKind::Reborrow(lender) => lender,
            _ => pick.receiver,
        };
        if !matches!(
            self.lang_of(self.cx.ty(pointer)),
            Some(LangItem::RefDyn | LangItem::BoxDyn)
        ) {
            return None;
        }
        match self.cx.kind(pointer) {
            ExprKind::Deref(outer)
                if self.cx.head(self.cx.ty(outer)) == Head::Reference(Access::Shared) =>
                self.own_immutable(outer),
            _ => self.own_immutable(pointer),
        }
    }

    /// A closure opens what it captures for itself.
    fn own_immutable(&self, place: Expr) -> Option<Span>
        requires { HasExpr self.now.cx place }
    {
        let ExprKind::Variable(variable) = self.cx.kind(place) else {
            return None;
        };
        let declaration = self.cx.declaration(variable);
        let is_own = variable.index() >= self.cx.frame().first_variable;
        if is_own && !declaration.is_mutable() && declaration.name().len() > 0 {
            Some(declaration.name())
        } else {
            None
        }
    }

    fn opened_receiver(
        &mut self,
        span: Span,
        pick: Pick<'src>,
        hidden: Ty,
        object: Ty,
    ) -> Option<Expr>
        requires { HasPick self.old.cx pick × HasTy self.old.cx hidden × HasTy self.old.cx object }
        ensures { Grows self.old.cx self.new.cx × IfSome result (HasExpr self.new.cx) }
    {
        // Elaboration opens this one after the other arguments, so that they can still read it, or
        // drop it as they leave early.
        let is_held = holder_of(&self.cx, pick.method).is_some();
        let is_late = opener(pick.method)? == LangItem::OpenMut || is_held;
        if self.cx.frame().is_async || is_late && !names_self_after(&self.cx, pick.method) {
            return Some(pick.receiver);
        }
        self.open_now(
            span,
            (opener(pick.method)?, is_held),
            pick.receiver,
            hidden,
            object,
        )
    }

    /// `how` has the opener, and whether the method takes the box itself.
    pub(super) fn open_now(
        &mut self,
        span: Span,
        how: (LangItem, bool),
        receiver: Expr,
        hidden: Ty,
        object: Ty,
    ) -> Option<Expr>
        requires {
            Takes how.0 2
            × HasExpr self.old.cx receiver
            × HasTy self.old.cx hidden
            × HasTy self.old.cx object
        }
        ensures { Grows self.old.cx self.new.cx × IfSome result (HasExpr self.new.cx) }
    {
        let (lang, is_held) = how;
        if self.is_counted_dyn(self.cx.ty(receiver)) {
            return Some(receiver);
        }
        let pointer = self.open_pointer(span, lang, receiver, &[hidden, object])?;
        Some(match lang {
            LangItem::OpenRef => {
                let pointee = self.cx.add(ExprKind::Deref(pointer), hidden, span);
                self.cx.add(
                    ExprKind::Borrow(Access::Shared, pointee),
                    self.cx.ty(pointer),
                    span,
                )
            }
            LangItem::OpenBox if !is_held => self
                .cx
                .add(ExprKind::OverloadedDeref(pointer), hidden, span),
            _ => pointer,
        })
    }

    pub(super) fn open_pointer(
        &mut self,
        span: Span,
        lang: LangItem,
        object: Expr,
        types: &[Ty],
    ) -> Option<Expr>
        requires {
            HasExpr self.old.cx object
            × HasTys self.old.cx types.now
            × Takes lang (length types.now)
        }
        ensures { Grows self.old.cx self.new.cx × IfSome result (HasExpr self.new.cx) }
    {
        let id = self.cx.lang(lang)?;
        let (function, parts) = self.instantiate_function(span, id, types);
        let ty = parts.as_slice()[0];
        let callee = Callee::Item(id, self.cx.add_types(types));
        let operands = if lang == LangItem::OpenBox {
            let (allocator, fields) = (self.cx.child(function, 2), self.cx.add_fields(&[]));
            let global = self.cx.add(ExprKind::Construct(0, fields), allocator, span);
            self.cx.add_exprs(&[object, global])
        } else {
            self.cx.add_exprs(&[object])
        };
        Some(self.cx.add(ExprKind::Call(callee, operands), ty, span))
    }

    fn signature_at(&mut self, span: Span, pick: Pick<'src>, hidden: Ty, types: &[Ty]) -> Ty
        requires {
            HasPick self.old.cx pick
            × HasTy self.old.cx hidden
            × HasTys self.old.cx types.now
            × AreEnough pick.method.item.now types.now
        }
        ensures { Grows self.old.cx self.new.cx × HasTy self.new.cx result }
    {
        if let Some(&own) = types.first() {
            self.cx.unify(own, hidden);
        }
        let Method { item, signature } = pick.method;
        self.cx.require_bounds(item, types);
        let ty = self.instantiate(span, item, signature.ty(), types);
        self.solve();
        ty
    }
}

pub(super) fn opener(method: Method) -> Option<LangItem>
    ensures { IfSome result (λ it. Takes it 2) }
{
    match method.signature.receiver()? {
        Receiver::Reference(Access::Shared) => Some(LangItem::OpenRef),
        Receiver::Reference(Access::Unique) => Some(LangItem::OpenMut),
        Receiver::Value => Some(LangItem::OpenBox),
        _ => None,
    }
}
