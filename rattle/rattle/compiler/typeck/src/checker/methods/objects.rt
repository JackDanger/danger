// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Calls of a `dyn`'s methods.

ghost { from Rattle.typeck.specs.Forms use Continues, HasSite };
ghost {
  from Rattle.typeck.specs.Ids use Grows, HasCallee, HasItem, HasMethod, HasPick, HasTy, HasTys
};
ghost { from Rattle.types.specs.Table use Has };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Quantifiers use All };

use super::{Pick, inherited_count};
use crate::checker::Checker;
use crate::checker::calls::Site;
use crate::checker::steps::Step;
use crate::context::Context;
use crate::{Callee, Error, Feature};
use base::{ItemId, SmallVec, Span};
use resolve::Method;
use traits::Implements;
use types::{Access, Head, Item, LangItem, Owner, Parameter, Receiver, Ty};
use walk::Preorder;

impl<'src> Checker<'src> {
    /// A `final fn` runs on the pointer if that passes each call on, so the `dyn` needn't be opened.
    /// So does a generic method of the library's, since a `dyn` promises nothing of one.
    #[inline]
    pub(super) fn on_pointer(&mut self, pick: Pick<'src>) -> Pick<'src>
        requires { HasPick self.old.cx pick }
        ensures { Grows self.old.cx self.new.cx × HasPick self.new.cx result }
    {
        let (item, signature) = (pick.method.item, pick.method.signature);
        if let Owner::Trait(trait_id, _) | Owner::Final(trait_id) = signature.owner()
            && self.cx.head(pick.self_ty) == Head::Dyn
            && (matches!(signature.owner(), Owner::Final(_))
                || inherited_count(item) < item.generics().parameters().len()
                    && item.is_in_library())
            && let Some(Receiver::Reference(access)) = signature.receiver()
            && self.passes_on(trait_id, pick)
        {
            let pointer = self.cx.ty(pick.receiver);
            return Pick {
                method: pick.method,
                self_ty: pointer,
                receiver: self.borrow(access, pick.receiver),
            };
        }
        pick
    }

    #[inline(never)]
    fn passes_on(&mut self, trait_id: ItemId, pick: Pick<'src>) -> bool
        requires { HasPick self.old.cx pick }
        ensures { Grows self.old.cx self.new.cx }
    {
        let Some(twin) = self.cx.items().twin_of(trait_id) else {
            return false;
        };
        self.cx.is_trait(twin)
            && self.cx.probe(twin, pick.self_ty) == Implements::Maybe
            && self.cx.is_trait(trait_id)
            && self.cx.probe(trait_id, self.cx.ty(pick.receiver)) == Implements::Maybe
    }

    /// This also refuses a call of `drop`.
    #[inline(never)]
    pub(super) fn call_through_dyn(
        &mut self,
        site: Site<'src>,
        pick: Pick<'src>,
        trait_id: ItemId,
        written: syntax::Segment<'src>,
    ) -> Step
        requires { HasSite self.old.cx site × HasPick self.old.cx pick }
        ensures { Continues self.old.cx self.new.cx result }
    {
        let (span, Method { item, signature }) = (site.span, pick.method);
        let types = self.cx.fresh_arguments(item);
        self.written_arguments(item, written, types.as_slice());
        if self.cx.lang(LangItem::Drop) == Some(trait_id) {
            return self.reject_call(site, Error::ExplicitDrop);
        }

        if signature.receiver() == Some(Receiver::Value)
            || matches!(signature.owner(), Owner::Final(_))
            || has_other_self(&self.cx, pick.method)
            || self.cx.must_open(span)
        {
            return self.call_opened(site, pick, types.as_slice());
        } else if typed_bindings(&self.cx, pick.self_ty) > 1
            && has_indirect_argument(item, inherited_count(item))
        {
            return self.reject_call(site, Error::Unsupported(Feature::ProjectionThroughDyn));
        }
        let error_count = self.cx.error_count();
        self.dyn_arguments(span, item, pick.self_ty, trait_id, types.as_slice());
        let ty = self.instantiate(span, item, signature.ty(), types.as_slice());
        let callee = Callee::Dyn(item.id(), self.add_instance(item, types.as_slice()));
        self.solve();
        let shows_witness = self.shows_hidden_witness(item, types.as_slice(), ty);
        if shows_witness || self.cx.lacks_projection_since(error_count) {
            self.open_next_time(span, pick);
        }
        if shows_witness {
            return self.reject_call(site, Error::Unsupported(Feature::ImplThroughDyn));
        }
        self.apply_type(site, callee, ty, Some(pick.receiver))
    }

    /// `Trait::method`, given a pointer to a `dyn` that has the trait, is a call through that. This
    /// gives the callee, and the type of its receiver.
    #[inline(never)]
    pub(crate) fn path_through_dyn(
        &mut self,
        span: Span,
        callee: Callee,
        pointer: Ty,
    ) -> Option<(Callee, Ty)>
        requires { HasCallee self.old.cx callee × HasTy self.old.cx pointer }
        ensures {
            Grows self.old.cx self.new.cx
            × IfSome result (λ it. HasCallee self.new.cx it.0 × HasTy self.new.cx it.1)
        }
    {
        let Callee::Item(id, run) = callee else {
            return None;
        };
        let (object, (item, signature)) = (self.dyn_of(pointer)?, self.cx.signature(id));
        let (trait_id, access) = table_call(&self.cx, Method { item, signature })?;
        let types = SmallVec::from_slice(self.cx.types(run));
        if types.len() != item.generics().parameters().len()
            || !self.hand_to_dyn(trait_id, object, types.as_slice(), inherited_count(item))
        {
            return None;
        }

        self.dyn_arguments(span, item, object, trait_id, types.as_slice());
        let ty = self.instantiate(span, item, signature.ty(), types.as_slice());
        self.solve();
        if self.shows_hidden_witness(item, types.as_slice(), ty) {
            self.report(span, Error::Unsupported(Feature::ImplThroughDyn));
        }
        let receiver = match access {
            Access::Shared => self.wide_type(LangItem::RefDyn, object),
            Access::Pinned => self.wide_type(LangItem::PinDyn, object),
            _ => self.wide_type(LangItem::MutDyn, object),
        };
        Some((Callee::Dyn(id, run), receiver?))
    }

    /// If a method's `Self` can be this `dyn`, withdraws the goal that it implements the trait.
    fn hand_to_dyn(&mut self, trait_id: ItemId, object: Ty, types: &[Ty], inherited: usize) -> bool
        requires { HasTy self.old.cx object × HasTys self.old.cx types.now }
        ensures { Grows self.old.cx self.new.cx }
    {
        if inherited == 0 || inherited > types.len() || typed_bindings(&self.cx, object) > 0 {
            return false;
        }
        if !self.cx.may_unify(types[0], object) || self.cx.dyn_bounds(object, trait_id).is_empty() {
            return false;
        }
        self.wake_goals();
        self.cx.withdraw(types[inherited - 1])
    }

    /// For a call that names a type or an impl that the `dyn` leaves open.
    #[cold]
    fn open_next_time(&mut self, call: Span, pick: Pick<'src>)
        requires { HasPick self.old.cx pick }
        ensures { Grows self.old.cx self.new.cx }
    {
        if self.bars_opening(pick).is_none() {
            self.open(call, pick);
        }
    }

    /// Whether a call's signature or its trait's arguments hold a witness that the `dyn` hides.
    fn shows_hidden_witness(&self, method: &Item, types: &[Ty], signature: Ty) -> bool
        requires { HasTys self.now.cx types.now × HasTy self.now.cx signature }
    {
        let Some(of_trait) = types.get(..inherited_count(method)) else {
            self.cx.note_flaw();
            return true;
        };
        self.holds_hidden_witness(&[signature]) || self.holds_hidden_witness(of_trait)
    }

    /// The `dyn` gives the trait's arguments, so only the method's own bounds need witnesses.
    fn dyn_arguments(
        &mut self,
        span: Span,
        method: &Item,
        object: Ty,
        trait_id: ItemId,
        types: &[Ty],
    )
        requires {
            HasItem self.old.cx method.now
            × HasTy self.old.cx object
            × HasTys self.old.cx types.now
            × (length types.now ≡ length method.now.generics.parameters)
        }
        ensures { Grows self.old.cx self.new.cx }
    {
        let bound = match self.cx.dyn_bound(object, trait_id) {
            Some(bound) => bound,
            None => {
                let found = self.cx.dyn_bounds(object, trait_id);
                let feature = if found.is_empty() {
                    Feature::ProjectionThroughDyn
                } else {
                    Feature::RepeatedDynTrait
                };
                self.report(span, Error::Unsupported(feature));
                self.error_type()
            }
        };
        let is_known = !matches!(self.cx.head(bound), Head::Error);

        let (parameters, inherited) = (method.generics().parameters(), inherited_count(method));
        for index in 0..parameters.len() {
            if index + 1 < inherited && is_known {
                self.expect(span, self.cx.child(bound, index), types[index]);
            } else if index < inherited {
                self.expect(span, bound, types[index]);
            } else if let Parameter::Witness(declared) = &parameters[index] {
                let own = self.instantiate(span, method, *declared, types);
                let witness = self.require(span, own);
                self.cx.unify(types[index], witness);
            }
        }

        self.cx.require_outliving_types(method, types);
    }
}

/// If a `dyn`'s table can call a method, its trait and how it borrows `self`.
fn table_call(cx: &Context, method: Method) -> Option<(ItemId, Access)>
    requires { HasItem cx.now method.item.now × Has method.item.now.table method.signature.now.ty }
{
    let Owner::Trait(trait_id, _) = method.signature.owner() else {
        return None;
    };
    match method.signature.receiver()? {
        _ if has_other_self(cx, method) => None,
        Receiver::Reference(Access::Shared) => Some((trait_id, Access::Shared)),
        Receiver::Reference(Access::Unique) => Some((trait_id, Access::Unique)),
        Receiver::Reference(Access::Pinned) => Some((trait_id, Access::Pinned)),
        _ => None,
    }
}

/// Whether a method names `Self` anywhere but in its receiver. Two `dyn`s may hide different types.
fn has_other_self(cx: &Context, method: Method) -> bool
    requires { HasItem cx.now method.item.now × Has method.item.now.table method.signature.now.ty }
{
    let Method { item, signature } = method;
    let parts = item.table().children_at(signature.ty());
    for index in 0..parts.len() {
        if index != 1 && names_self(item, parts[index]) {
            return true;
        }
    }

    let parameters = item.generics().parameters();
    for position in inherited_count(item)..parameters.len() {
        if matches!(&parameters[position], Parameter::Witness(bound) if names_self(item, *bound)) {
            return true;
        }
    }
    false
}

/// Whether an argument after the receiver, or a bound on one, names any of the trait's parameters.
pub(super) fn names_self_after(cx: &Context, method: Method) -> bool
    requires { HasMethod cx.now method }
{
    let Method { item, signature } = method;
    let parts = item.table().children_at(signature.ty());
    for index in 2..parts.len() {
        if names_inherited(item, parts[index]) {
            return true;
        }
    }

    let parameters = item.generics().parameters();
    for position in inherited_count(item)..parameters.len() {
        if matches!(&parameters[position], Parameter::Witness(bound) if names_inherited(item, *bound))
        {
            return true;
        }
    }
    false
}

fn names_inherited(item: &Item, declared: Ty) -> bool
    requires { Has item.now.table declared }
{
    for index in 0..item.generics().inherited() {
        if item.table().contains_at(declared, Head::Parameter(index)) {
            return true;
        }
    }
    false
}

/// How many bindings such as `Of<u8> = ..` a `dyn` has.
pub(super) fn typed_bindings(cx: &Context, ty: Ty) -> usize
    requires { HasTy cx.now ty }
{
    let (mut parts, mut count) = (Preorder::new(ty), 0usize);
    while let Some(part) = parts.next() {
        let children = cx.children(part);
        match cx.head(part) {
            Head::Binding(_) if children.len() > 1 => count = count.saturating_add(1),
            Head::Dyn | Head::Bound { .. } | Head::Binding(_) => parts.enter(children),
            _ => {}
        }
    }
    count
}

/// Whether a family's argument has a trait's parameter or an associated type. The borrow checker
/// couldn't tell which of a `dyn`'s bindings that is.
fn has_indirect_argument(method: &Item, inherited: usize) -> bool {
    let table = method.table();
    for index in 0..table.len() {
        if let (Head::Apply(_), [_, own @ ..]) = (
            table.head_at(Ty::from_index(index)),
            table.children_at(Ty::from_index(index)),
        )
            && any_is_indirect(table, own, inherited)
        {
            return true;
        }
    }
    false
}

fn any_is_indirect(table: &types::Table, types: &[Ty], inherited: usize) -> bool
    requires { All (Has table.now) types.now }
{
    let mut parts = Preorder::over(types);
    while let Some(part) = parts.next() {
        match table.head_at(part) {
            Head::Parameter(index) if index as usize >= inherited => {}
            Head::Parameter(_) | Head::Part(_) => return true,
            _ => parts.enter(table.children_at(part)),
        }
    }
    false
}

fn names_self(item: &Item, declared: Ty) -> bool
    requires { Has item.now.table declared }
{
    item.table().contains_at(declared, Head::Parameter(0))
}
