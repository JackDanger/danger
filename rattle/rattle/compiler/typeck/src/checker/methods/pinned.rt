// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The methods of a pinned pointer itself. A reader takes their names for those, so none of them may
//! reach the pointee's method of the same name.

ghost { from Rattle.typeck.specs.Ids use Builds, Grows, HasExpr, HasPick, HasTy };
ghost { from RattleLemmas.Options use IfSome };

use super::Pick;
use crate::checker::Checker;
use crate::checker::calls::Site;
use crate::{Error, Expr, Feature};
use base::Span;
use types::{Access, Head, LangItem, Ty};

#[derive(Clone, Copy, PartialEq, Eq)]
enum Pointer {
    Shared,
    Unique,
    Boxed,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum PinMethod {
    AsMut,
    AsRef,
    Set,
    IntoRef,
    GetMut,
    GetRef,
    Unsupported,
}

impl<'src> Checker<'src> {
    #[inline]
    pub(super) fn pin_method(&self, ty: Ty, name: &str) -> Option<PinMethod>
        requires { HasTy self.now.cx ty }
    {
        method_named(self.pinned_pointer(ty)?, name)
    }

    #[inline]
    fn pinned_pointer(&self, ty: Ty) -> Option<Pointer>
        requires { HasTy self.now.cx ty }
    {
        if matches!(self.cx.head(ty), Head::Reference(Access::Pinned)) {
            return Some(Pointer::Unique);
        }
        if self.is_pinned_box(ty) {
            return Some(Pointer::Boxed);
        }
        match self.lang_of(ty)? {
            LangItem::PinDyn => Some(Pointer::Unique),
            LangItem::PinBoxDyn => Some(Pointer::Boxed),
            LangItem::PinRef => match self.lang_of(self.as_pin_ref(ty)?) {
                Some(LangItem::MutSlice) => Some(Pointer::Unique),
                _ => Some(Pointer::Shared),
            },
            _ => None,
        }
    }

    pub(crate) fn is_pinned_pointer(&self, ty: Ty) -> bool
        requires { HasTy self.now.cx ty }
    {
        self.pinned_pointer(ty).is_some()
    }

    /// `PinBox` is no lang item, but its form for a `dyn` is.
    #[inline]
    fn is_pinned_box(&self, ty: Ty) -> bool
        requires { HasTy self.now.cx ty }
    {
        let Head::Named(id) = self.cx.head(ty) else {
            return false;
        };
        let form = self.cx.definition(id).1.dyn_form();
        form.is_some() && form == self.cx.lang(LangItem::PinBoxDyn)
    }

    /// Whether this is the library's own version, or takes the pointer by value where the pointer's
    /// method would borrow it.
    pub(super) fn comes_before(&self, pick: Pick<'src>, own: PinMethod) -> bool
        requires { HasPick self.now.cx pick }
    {
        let is_its_own = pick.method.item.is_in_library()
            && self.pinned_pointer(pick.self_ty).is_some();
        is_its_own
            || (matches!(own, PinMethod::AsMut | PinMethod::AsRef | PinMethod::Set)
                && self.pinned_pointer(self.cx.ty(pick.receiver)).is_some())
    }

    #[inline(never)]
    pub(super) fn call_pin_method(
        &mut self,
        site: Site<'src>,
        own: PinMethod,
        pointer: Expr,
    ) -> Expr
        requires { HasExpr self.old.cx pointer }
        ensures { Builds self.old.cx self.new.cx result }
    {
        let unsupported = Error::Unsupported(Feature::PinMethod);
        if site.arguments.len() > 0 {
            return self.reject(site.span, unsupported);
        }
        match self.lend_pinned(site.span, own, pointer) {
            Some(lent) => self.called(site.span, lent),
            None => self.reject(site.span, unsupported),
        }
    }

    fn lend_pinned(&mut self, span: Span, own: PinMethod, pointer: Expr) -> Option<Expr>
        requires { HasExpr self.old.cx pointer }
        ensures { Grows self.old.cx self.new.cx × IfSome result (HasExpr self.new.cx) }
    {
        let ty = self.cx.ty(pointer);
        if own == PinMethod::AsMut && self.lang_of(ty) == Some(LangItem::PinDyn) {
            return Some(self.repin(pointer, ty));
        }
        if !matches!(self.cx.head(ty), Head::Reference(Access::Pinned))
            && self.as_shared_pin(ty).is_none()
        {
            return None;
        }

        let place = self.autoderef(pointer)?;
        match own {
            PinMethod::AsMut => Some(self.borrow(Access::Pinned, place)),
            PinMethod::AsRef | PinMethod::IntoRef => Some(self.pin_shared(span, place)),
            // Elaboration requires `Unpin`, as it does for `&mut *pointer`.
            PinMethod::GetMut => Some(self.borrow(Access::Unique, place)),
            PinMethod::GetRef => Some(self.borrow(Access::Shared, place)),
            PinMethod::Set | PinMethod::Unsupported => None,
        }
    }
}

fn method_named(pointer: Pointer, name: &str) -> Option<PinMethod> {
    if name == "as_ref" {
        return Some(PinMethod::AsRef);
    }
    if name == "deref" || name == "deref_mut" {
        return Some(PinMethod::Unsupported);
    }
    match pointer {
        Pointer::Shared if name == "get_ref" => Some(PinMethod::GetRef),
        Pointer::Shared if name == "map_unchecked" => Some(PinMethod::Unsupported),
        Pointer::Shared | Pointer::Boxed if name == "clone" || name == "to_owned" => Some(
            PinMethod::Unsupported,
        ),
        Pointer::Shared => None,
        _ if name == "as_mut" => Some(PinMethod::AsMut),
        _ if name == "set" => Some(PinMethod::Set),
        Pointer::Boxed => None,
        _ if name == "into_ref" => Some(PinMethod::IntoRef),
        _ if name == "get_mut" => Some(PinMethod::GetMut),
        _ if name == "as_deref_mut" || name == "get_unchecked_mut" || name == "map_unchecked_mut" =>
            Some(PinMethod::Unsupported),
        _ => None,
    }
}
