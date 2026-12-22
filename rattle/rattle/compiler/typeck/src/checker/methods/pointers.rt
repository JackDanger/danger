// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Methods that take `self` in a pointer, as in `self: Box<Self>` and `self: &Arc<Self>`.

ghost { from Rattle.typeck.specs.Ids use Grows, HasExpr, HasMethod, HasPick, HasTy };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Quantifiers use All };
ghost { from RattleLemmas.Results use IfOk };

use super::{Pick, Probe, Search};
use crate::Expr;
use crate::checker::Checker;
use crate::context::Context;
use base::ItemId;
use resolve::Method;
use types::{Access, Head, ItemKind, Items, LangItem, Owner, Receiver, Ty, UnknownKind};

/// What holds a method's `self`.
#[derive(Clone, Copy)]
pub(super) struct Holder {
    pointer: ItemId,
    pub(super) is_borrowed: bool,
}

impl<'src> Checker<'src> {
    /// A method that takes this pointer or this reference to one, or that borrows this pointer.
    pub(super) fn search_pointee(
        &mut self,
        place: Expr,
        borrows: bool,
        name: &str,
        in_scope: &[Method<'src>],
    ) -> Search<'src>
        requires { HasExpr self.old.cx place × All (HasMethod self.old.cx) in_scope.now }
        ensures {
            Grows self.old.cx self.new.cx
            × IfOk result (λ found. IfSome found (HasPick self.new.cx))
        }
    {
        let Some((holder, pointee)) = self.as_holder(self.cx.ty(place), borrows) else {
            return Ok(None);
        };
        let inherent = self.cx.inherent_methods(name, pointee);
        let found = self.probe_in(
            Some(holder),
            pointee,
            Receiver::Value,
            inherent.as_slice(),
            in_scope,
        )?;
        let ty = self.cx.ty(place);
        let Some((method, self_ty)) = self.or_in_dyn_impl(found, ty, holder, pointee, name)? else {
            return Ok(None);
        };
        let receiver = if borrows {
            self.borrow(Access::Shared, place)
        } else {
            place
        };
        Ok(Some(Pick {
            method,
            self_ty,
            receiver,
        }))
    }

    /// A reference to a `dyn` is left to the next step, which lends it again.
    fn or_in_dyn_impl(
        &mut self,
        found: Option<(Method<'src>, Ty)>,
        pointer: Ty,
        holder: Holder,
        pointee: Ty,
        name: &str,
    ) -> Probe<'src>
        requires {
            IfSome found (λ it. HasMethod self.old.cx it.0 × HasTy self.old.cx it.1)
            × HasTy self.old.cx pointer
            × HasTy self.old.cx pointee
        }
        ensures {
            Grows self.old.cx self.new.cx
            × IfOk result
                (λ found. IfSome found (λ it. HasMethod self.new.cx it.0 × HasTy self.new.cx it.1))
        }
    {
        if !holder.is_borrowed && self.referent(pointer).is_some() {
            return Ok(found);
        }
        let of_impl = self.probe_dyn_impls(Some(holder), pointee, name)?;
        self.only_one(found, of_impl)
    }

    /// A method of an `impl dyn Trait` that takes this reference to the `dyn`.
    pub(super) fn probe_dyn_reference(
        &mut self,
        reference: Ty,
        object: Ty,
        name: &str,
    ) -> Probe<'src>
        requires { HasTy self.old.cx reference × HasTy self.old.cx object }
        ensures {
            Grows self.old.cx self.new.cx
            × IfOk result
                (λ found. IfSome found (λ it. HasMethod self.new.cx it.0 × HasTy self.new.cx it.1))
        }
    {
        let holder = match self.cx.head(reference) {
            Head::Named(pointer) if self.cx.lang(LangItem::RefDyn) != Some(pointer) => Some(Holder {
                pointer,
                is_borrowed: false,
            }),
            _ => None,
        };
        self.probe_dyn_impls(holder, object, name)
    }

    /// The same, in any pointer. With `None` it takes `&self`. Such an impl is kept as one for `&dyn Trait`.
    fn probe_dyn_impls(&mut self, holder: Option<Holder>, object: Ty, name: &str) -> Probe<'src>
        requires { HasTy self.old.cx object }
        ensures {
            Grows self.old.cx self.new.cx
            × IfOk result
                (λ found. IfSome found (λ it. HasMethod self.new.cx it.0 × HasTy self.new.cx it.1))
        }
    {
        if self.cx.head(object) != Head::Dyn {
            return Ok(None);
        }
        let Some(shared) = self.wide_type(LangItem::RefDyn, object) else {
            return Ok(None);
        };
        let inherent = self.cx.inherent_methods(name, shared);
        let found = self.probe_in(holder, shared, Receiver::Value, inherent.as_slice(), &[])?;
        match found {
            Some((method, _)) if is_in_dyn_impl(self.cx.items(), method) => Ok(found),
            _ => Ok(None),
        }
    }

    /// A `dyn`'s traits and its impls have no order between them.
    pub(super) fn only_one(
        &self,
        of_trait: Option<(Method<'src>, Ty)>,
        of_impl: Option<(Method<'src>, Ty)>,
    ) -> Probe<'src>
        requires {
            IfSome of_trait (λ it. HasMethod self.now.cx it.0 × HasTy self.now.cx it.1)
            × IfSome of_impl (λ it. HasMethod self.now.cx it.0 × HasTy self.now.cx it.1)
        }
        ensures {
            IfOk result
              (λ found. IfSome found (λ it. HasMethod self.now.cx it.0 × HasTy self.now.cx it.1))
        }
    {
        match (of_trait, of_impl) {
            (Some(_), Some(_)) => Err(resolve::Error::AmbiguousName),
            (Some(_), None) => Ok(of_trait),
            (None, _) => Ok(of_impl),
        }
    }

    /// A method that takes `&pin const self`, for a place of its `Self`.
    pub(super) fn search_shared_pin(
        &mut self,
        place: Expr,
        inherent: &[Method<'src>],
        in_scope: &[Method<'src>],
    ) -> Search<'src>
        requires {
            HasExpr self.old.cx place
            × All (HasMethod self.old.cx) inherent.now
            × All (HasMethod self.old.cx) in_scope.now
        }
        ensures {
            Grows self.old.cx self.new.cx
            × IfOk result (λ found. IfSome found (HasPick self.new.cx))
        }
    {
        let Some(pointer) = self.cx.lang(LangItem::PinRef) else {
            return Ok(None);
        };
        let holder = Holder {
            pointer,
            is_borrowed: false,
        };
        let ty = self.cx.ty(place);
        let found = self.probe_in(Some(holder), ty, Receiver::Value, inherent, in_scope)?;
        let Some((method, self_ty)) = found else {
            return Ok(None);
        };
        Ok(Some(Pick {
            method,
            self_ty,
            receiver: self.pin_shared(self.cx.span(place), place),
        }))
    }

    /// With the pointer's first argument, or what a `&pin const` points to.
    fn as_holder(&self, written: Ty, borrows: bool) -> Option<(Holder, Ty)>
        requires { HasTy self.now.cx written }
        ensures { IfSome result (λ it. HasTy self.now.cx it.1) }
    {
        let (ty, is_borrowed) = match self.cx.as_reference(written) {
            Some((Access::Shared, inner)) if !borrows => (inner, true),
            _ => (written, borrows),
        };
        if let Head::Named(pointer) = self.cx.head(ty)
            && let Some(pointee) = self.held_by(ty)
            && self.cx.unknown_kind(pointee) != Some(UnknownKind::Any)
        {
            return Some((
                Holder {
                    pointer,
                    is_borrowed,
                },
                pointee,
            ));
        }
        None
    }

    fn held_by(&self, pointer: Ty) -> Option<Ty>
        requires { HasTy self.now.cx pointer }
        ensures { IfSome result (HasTy self.now.cx) }
    {
        let first = *self.cx.children(pointer).first()?;
        if self.cx.head(first) == Head::Dyn || self.candidate(LangItem::Deref, pointer).is_some() {
            return Some(first);
        }
        self.as_shared_pin(pointer)
    }
}

/// Whether a method takes `self` in this pointer or its form for a `dyn`, or with `None` in none.
#[inline]
pub(super) fn takes_self_in(cx: &Context, method: Method, given: Option<Holder>) -> bool
    requires { HasMethod cx.now method }
{
    match (holder_of(cx, method), given) {
        (None, None) => true,
        (Some(own), Some(other)) => {
            own.is_borrowed == other.is_borrowed
                && (own.pointer == other.pointer
                    || dyn_form(cx.items(), own.pointer) == Some(other.pointer))
        }
        _ => false,
    }
}

/// Whether a method takes `self` in the pointer whose form for a `dyn` this is.
pub(super) fn takes_in_form(cx: &Context, method: Method, form: Ty) -> bool
    requires { HasMethod cx.now method × HasTy cx.now form }
{
    match (holder_of(cx, method), cx.head(form)) {
        (Some(own), Head::Named(id)) => {
            !own.is_borrowed && dyn_form(cx.items(), own.pointer) == Some(id)
        }
        _ => false,
    }
}

pub(crate) fn dyn_form(items: &Items, id: ItemId) -> Option<ItemId> {
    match items.find(id)?.kind() {
        ItemKind::Type(it) => it.dyn_form(),
        _ => None,
    }
}

pub(super) fn holder_of(cx: &Context, method: Method) -> Option<Holder>
    requires { HasMethod cx.now method }
{
    if method.signature.receiver() != Some(Receiver::Value) {
        return None;
    }
    let table = method.item.table();
    let first = *table.children_at(method.signature.ty()).get(1)?;
    let holder = match table.head_at(first) {
        Head::Named(pointer) => Holder {
            pointer,
            is_borrowed: false,
        },
        Head::Reference(_) => match table.head_at(*table.children_at(first).first()?) {
            Head::Named(pointer) => Holder {
                pointer,
                is_borrowed: true,
            },
            _ => return None,
        },
        _ => return None,
    };

    if self_head(cx.items(), method) == Some(table.head_at(first)) {
        None
    } else {
        Some(holder)
    }
}

fn is_in_dyn_impl(items: &Items, method: Method) -> bool {
    if let Owner::Impl(owner) = method.signature.owner() {
        return matches!(items.find(owner), Some(it) if it.is_impl_for_dyn());
    }
    false
}

fn self_head(items: &Items, method: Method) -> Option<Head> {
    if let Owner::Impl(owner) = method.signature.owner()
        && let Some(item) = items.find(owner)
        && let ItemKind::Impl(it) = item.kind()
    {
        return Some(item.own_table().head_at(it.self_ty()));
    }
    None
}
