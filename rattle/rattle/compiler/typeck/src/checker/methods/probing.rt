// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which candidate method takes a type in a given way.

ghost { from Rattle.typeck.specs.Ids use Grows, HasAnyTy, HasMethod, HasTrait, HasTy };
ghost { from Rattle.types.specs.Table use Has };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Quantifiers use All };
ghost { from RattleLemmas.Results use IfOk };

use super::pointers::{Holder, takes_self_in};
use super::{Probe, inherited_count};
use crate::Feature;
use crate::checker::Checker;
use base::ItemId;
use resolve::Method;
use traits::Implements;
use types::{Access, Head, LangItem, Owner, Receiver, Ty};

impl<'src> Checker<'src> {
    /// A method whose receiver is this reference, slice or `dyn` reference.
    pub(super) fn probe_pointer(
        &mut self,
        pointer: Ty,
        name: &str,
        in_scope: &[Method<'src>],
    ) -> Probe<'src>
        requires { HasTy self.old.cx pointer × All (HasMethod self.old.cx) in_scope.now }
        ensures {
            Grows self.old.cx self.new.cx
            × IfOk result
                (λ found. IfSome found (λ it. HasMethod self.new.cx it.0 × HasTy self.new.cx it.1))
        }
    {
        let found = self.probe_referent(pointer, name, in_scope)?;
        if found.is_some() || in_scope.is_empty() {
            return Ok(found);
        }
        self.probe_unsized(pointer, name, in_scope)
    }

    fn probe_referent(&mut self, pointer: Ty, name: &str, in_scope: &[Method<'src>]) -> Probe<'src>
        requires { HasTy self.old.cx pointer × All (HasMethod self.old.cx) in_scope.now }
        ensures {
            Grows self.old.cx self.new.cx
            × IfOk result
                (λ found. IfSome found (λ it. HasMethod self.new.cx it.0 × HasTy self.new.cx it.1))
        }
    {
        let (self_ty, taken) = match self.referent(pointer) {
            Some((pointee, access)) => (pointee, Receiver::Reference(access)),
            None => (pointer, Receiver::Value),
        };
        let inherent = self.cx.inherent_methods(name, self_ty);
        if self.cx.head(self_ty) != Head::Dyn {
            let found = self.probe(self_ty, taken, inherent.as_slice(), in_scope)?;
            // No borrow pins a place for a method that takes a value, so only this step finds those.
            if found.is_none() && taken == Receiver::Reference(Access::Pinned) {
                return self.probe(pointer, Receiver::Value, &[], in_scope);
            }
            return Ok(found);
        }

        // A `dyn` has only its own traits, but a pointer to one may have others.
        let of_trait = self.probe(self_ty, taken, inherent.as_slice(), &[])?;
        let of_impl = self.probe_dyn_reference(pointer, self_ty, name)?;
        match self.only_one(of_trait, of_impl)? {
            None => {
                let its_own = self.cx.inherent_methods(name, pointer);
                self.probe(pointer, Receiver::Value, its_own.as_slice(), in_scope)
            }
            own => Ok(own),
        }
    }

    /// A method that takes a `ty` in this way. An inherent one comes before any trait's.
    #[inline]
    pub(super) fn probe(
        &mut self,
        ty: Ty,
        taken: Receiver,
        inherent: &[Method<'src>],
        in_scope: &[Method<'src>],
    ) -> Probe<'src>
        requires {
            HasTy self.old.cx ty
            × All (HasMethod self.old.cx) inherent.now
            × All (HasMethod self.old.cx) in_scope.now
        }
        ensures {
            Grows self.old.cx self.new.cx
            × IfOk result
                (λ found. IfSome found (λ it. HasMethod self.new.cx it.0 × HasTy self.new.cx it.1))
        }
    {
        self.probe_in(None, ty, taken, inherent, in_scope)
    }

    /// The same, for a `self` that is in this pointer.
    pub(super) fn probe_in(
        &mut self,
        pointer: Option<Holder>,
        ty: Ty,
        taken: Receiver,
        inherent: &[Method<'src>],
        in_scope: &[Method<'src>],
    ) -> Probe<'src>
        requires {
            HasTy self.old.cx ty
            × All (HasMethod self.old.cx) inherent.now
            × All (HasMethod self.old.cx) in_scope.now
        }
        ensures {
            Grows self.old.cx self.new.cx
            × IfOk result
                (λ found. IfSome found (λ it. HasMethod self.new.cx it.0 × HasTy self.new.cx it.1))
        }
    {
        let (mut found, mut is_ambiguous) = (None, false);
        for &method in inherent {
            if takes_self_in(&self.cx, method, pointer)
                && self.takes_inherent(method, ty, taken, in_scope)
            {
                self.doubt_inherent(method, ty);
                is_ambiguous = found.is_some();
                found = Some((method, ty));
            }
        }

        let is_inherent = found.is_some();
        if found.is_none() {
            let lent = self.lent_to(in_scope, ty, taken);
            for &method in in_scope {
                if takes_self_in(&self.cx, method, pointer)
                    && let Some(self_ty) = self.implementor(method, ty, lent, taken)
                {
                    is_ambiguous = found.is_some();
                    found = Some((method, self_ty));
                }
            }
        }

        if is_ambiguous {
            self.probe_forms(
                ty,
                taken,
                if is_inherent { inherent } else { in_scope },
                is_inherent,
            )
        } else if is_inherent
            && let Some(form) = self.expected_form(found, taken, in_scope)
        {
            Ok(Some(form))
        } else {
            Ok(found)
        }
    }

    /// Some of the library's types have a method for the usual form of a trait's. If it gives text or a
    /// slice, no coercion makes that another type, so it gives way to the form whose result is expected.
    fn expected_form(
        &mut self,
        inherent: Option<(Method<'src>, Ty)>,
        taken: Receiver,
        in_scope: &[Method<'src>],
    ) -> Option<(Method<'src>, Ty)>
        requires {
            IfSome inherent (λ it. HasMethod self.old.cx it.0 × HasTy self.old.cx it.1)
            × All (HasMethod self.old.cx) in_scope.now
        }
        ensures {
            Grows self.old.cx self.new.cx
            × IfSome result (λ it. HasMethod self.new.cx it.0 × HasTy self.new.cx it.1)
        }
    {
        let (expected, (usual, ty)) = (self.lookup_result?, inherent?);
        if in_scope.is_empty()
            || !usual.item.is_in_library()
            || !self.lends_another(usual, expected)
        {
            return None;
        }

        let lent = self.lent_to(in_scope, ty, taken);
        self.only_form(expected, ty, lent, taken, in_scope)
    }

    fn only_form(
        &mut self,
        expected: Head,
        ty: Ty,
        lent: Ty,
        taken: Receiver,
        in_scope: &[Method<'src>],
    ) -> Option<(Method<'src>, Ty)>
        requires {
            HasTy self.old.cx ty × HasTy self.old.cx lent × All (HasMethod self.old.cx) in_scope.now
        }
        ensures {
            Grows self.old.cx self.new.cx
            × IfSome result (λ it. HasMethod self.new.cx it.0 × HasTy self.new.cx it.1)
        }
    {
        let mut found = None;
        for &method in in_scope {
            if result_head(method) == Some(expected)
                && method.item.is_in_library()
                && self.has_forms(method)
                && let Some(self_ty) = self.implementor(method, ty, lent, taken)
            {
                if found.is_some() {
                    return None;
                }
                found = Some((method, self_ty));
            }
        }
        found
    }

    /// Whether the method gives text or a slice, and something else is expected.
    fn lends_another(&self, method: Method, expected: Head) -> bool
        requires { HasMethod self.now.cx method }
    {
        let Some(Head::Named(id)) = result_head(method) else {
            return false;
        };
        expected != Head::Named(id)
            && (self.cx.lang(LangItem::RefStr) == Some(id)
                || self.cx.lang(LangItem::RefSlice) == Some(id))
    }

    fn has_forms(&self, method: Method) -> bool {
        let Some(trait_id) = method.signature.owner().enclosing_trait() else {
            return false;
        };
        let scope = self.cx.scope();
        !scope.forms_of(scope.origin_of(trait_id)).is_empty()
    }

    /// The methods of one trait's forms count as one method. The expected result picks among them.
    #[cold]
    fn probe_forms(
        &mut self,
        ty: Ty,
        taken: Receiver,
        methods: &[Method<'src>],
        are_assumed: bool,
    ) -> Probe<'src>
        requires { HasTy self.old.cx ty × All (HasMethod self.old.cx) methods.now }
        ensures {
            Grows self.old.cx self.new.cx
            × IfOk result
                (λ found. IfSome found (λ it. HasMethod self.new.cx it.0 × HasTy self.new.cx it.1))
        }
    {
        let (mut found, mut shared) = (None, None);
        let lent = self.lent_to(methods, ty, taken);
        for &method in methods {
            let (Owner::Trait(trait_id, _) | Owner::Final(trait_id)) = method.signature.owner()
            else {
                return Err(resolve::Error::AmbiguousName);
            };
            let Some(self_ty) = self.implementor(method, ty, lent, taken) else {
                continue;
            };

            let origin = self.cx.scope().origin_of(trait_id);
            let fits = self.lookup_result.is_some() && self.lookup_result == result_head(method);
            if shared.unwrap_or(origin) != origin
                || fits && found.is_some()
                || !are_assumed && self.may_be_assumed(origin, ty)
            {
                return Err(resolve::Error::AmbiguousName);
            }
            shared = Some(origin);
            if fits {
                found = Some((method, self_ty));
            }
        }

        if found.is_some() {
            Ok(found)
        } else {
            Err(resolve::Error::AmbiguousName)
        }
    }

    /// A `&_` tells nothing, since it might stand for a reference to something with no size.
    #[inline]
    pub(super) fn telling_head(&self, expected: Option<Ty>) -> Option<Head>
        requires { HasAnyTy self.now.cx expected }
    {
        let wanted = expected?;
        match self.cx.head(wanted) {
            Head::Reference(_) if self.holds_unknown(wanted) => None,
            head => Some(head),
        }
    }

    /// A method whose impl's bounds fail gives way to a trait's, or to one behind `Deref`. If there
    /// can be none, or if the method is the library's, the call gets the error.
    #[inline]
    fn takes_inherent(
        &mut self,
        method: Method,
        ty: Ty,
        taken: Receiver,
        in_scope: &[Method<'src>],
    ) -> bool
        requires { HasMethod self.old.cx method × HasTy self.old.cx ty }
        ensures { Grows self.old.cx self.new.cx }
    {
        if method.signature.receiver() != Some(taken) {
            return false;
        }
        let Owner::Impl(id) = method.signature.owner() else {
            return true;
        };
        if inherited_count(method.item) == 0
            || method.item.is_in_library()
            || (in_scope.is_empty() && self.candidate(LangItem::Deref, ty).is_none())
        {
            return true;
        }
        !self.cx.fails_impl(id, ty)
    }

    fn doubt_inherent(&mut self, method: Method, ty: Ty)
        requires { HasMethod self.old.cx method × HasTy self.old.cx ty }
        ensures { self.new.cx ≡ self.old.cx }
    {
        if let Owner::Impl(id) = method.signature.owner()
            && self.cx.is_contested_impl(id, ty)
        {
            self.lookup_doubt = self.lookup_doubt.or(Some(Feature::ContestedBound));
        }
    }

    /// The reference to `ty` that the methods that take a value would be given, if there are any.
    fn lent_to(&mut self, methods: &[Method<'src>], ty: Ty, taken: Receiver) -> Ty
        requires { HasTy self.old.cx ty }
        ensures { Grows self.old.cx self.new.cx × HasTy self.new.cx result }
    {
        match taken {
            Receiver::Reference(access @ (Access::Shared | Access::Unique))
                if methods
                    .iter()
                    .any(|it| it.signature.receiver() == Some(Receiver::Value)) => self
                .cx
                .reference(access, ty),
            _ => ty,
        }
    }

    /// The `Self` for which a trait's method takes a `ty` in this way: `ty`, or the reference to it.
    fn implementor(&mut self, method: Method, ty: Ty, lent: Ty, taken: Receiver) -> Option<Ty>
        requires { HasMethod self.old.cx method × HasTy self.old.cx ty × HasTy self.old.cx lent }
        ensures { Grows self.old.cx self.new.cx × HasAnyTy self.new.cx result }
    {
        let signature = method.signature;
        let (Owner::Trait(trait_id, _) | Owner::Final(trait_id)) = signature.owner() else {
            return None;
        };

        let self_ty = match (signature.receiver()?, taken) {
            (declared, _) if declared == taken => ty,
            (Receiver::Value, Receiver::Reference(Access::Shared | Access::Unique)) => lent,
            _ => return None,
        };
        match self.probe_lender(trait_id, self_ty) {
            Implements::Maybe => return Some(self_ty),
            Implements::No => {}
            Implements::TooComplex => self.lookup_doubt = Some(Feature::ComplexBound),
            Implements::Contested => {
                self.lookup_doubt = self.lookup_doubt.or(Some(Feature::ContestedBound));
                return Some(self_ty);
            }
        }
        None
    }

    /// The call will need the witness, unless a form of the same trait is picked in its place.
    fn probe_lender(&mut self, trait_id: ItemId, self_ty: Ty) -> Implements
        requires { HasTrait self.old.cx trait_id × HasTy self.old.cx self_ty }
        ensures { Grows self.old.cx self.new.cx }
    {
        let scope = self.cx.scope();
        if self.lookup_calls
            && matches!(self.cx.head(self_ty), Head::Named(_))
            && self.cx.has_candidate(trait_id, self_ty)
            && scope.forms_of(scope.origin_of(trait_id)).is_empty()
            && self.cx.keep_witness(trait_id, self_ty)
            && !self.cx.leads_to_contest(trait_id, false)
        {
            return Implements::Maybe;
        }
        self.cx.probe(trait_id, self_ty)
    }
}

fn result_head(method: Method) -> Option<Head>
    requires { Has method.item.now.table method.signature.now.ty }
{
    let table = method.item.table();
    Some(table.head_at(*table.children_at(method.signature.ty()).first()?))
}
