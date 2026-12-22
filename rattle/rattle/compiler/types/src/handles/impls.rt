// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Handles on impls of traits, and on the items that an `async fn` adds.

ghost { from Rattle.types.specs.Arity use IsBound };
ghost {
  from Rattle.types.specs.Internal.Handles use
    FillsIn, IsAt, IsChildOf, IsHeaderOf, IsListed, id_of, node_in
};
ghost { from Rattle.types.specs.Checks.Kinds use impl_in };
ghost { from Rattle.types.specs.Closure.Mentions use header_of };
ghost { from Rattle.types.specs.Closure.Shapes use HasFuture, HasHiddenImpls, future_id };
ghost { from Rattle.types.specs.Table use Has };
ghost { from Rattle.types.types use head-Head as Head };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Text use codes };

use super::{BoundRef, ClosedItems, DataRef, FamilyRef, ImplRef, ItemRef, KindRef, TypeRef};
use crate::{Head, Ty};
use base::ItemId;

#[derive(Clone, Copy)]
pub struct TraitImplRef<'a> {
    pub implementation: ImplRef<'a>,
    pub bound: BoundRef<'a>,
    pub ghost is_header: { IsHeaderOf implementation.item bound.ty },
}

/// What an `async fn` returns.
#[derive(Clone, Copy)]
pub struct FutureRef<'a> {
    pub ty: DataRef<'a>,
    /// Its impl of `Future`.
    pub polls: TraitImplRef<'a>,
    /// A linear future has no `Drop`.
    pub drops: Option<TraitImplRef<'a>>,
}

impl<'a> TypeRef<'a> {
    /// If its head is an impl.
    pub fn as_impl(self) -> Option<TraitImplRef<'a>>
        ensures some {
            IfSome result λ it.
              ((node_in self).head ≡ Head.Impl (id_of it.implementation.item))
              × IsListed self.item.items it.implementation.item
              × FillsIn it.implementation.item self
        }
        ensures none { result ≡ None → impl_in (node_in self).head ≡ None }
    {
        let Head::Impl(id) = self.head() else {
            return None;
        };
        Some(self.item.items.trait_impl(id))
    }
}

impl<'a> ItemRef<'a> {
    ghost { from Rattle.types.specs.Internal.Readings use IsHiddenIn };

    pub(super) fn hidden_impl(
        self,
        header: Ty,
        index: usize,
    ) -> Option<(FamilyRef<'a>, TraitImplRef<'a>)>
        requires has { Has self.item.now.table header }
        requires bound { IsBound self.item.now.table header }
        requires hidden { HasHiddenImpls self.items.items.now self.item.now header }
        requires header { header_of self.item.now.kind ≡ Some header }
        ensures { IfSome result λ it. IsHiddenIn self index it.0 it.1 }
    {
        let Head::Bound { trait_id, .. } = self.ty(header).head() else {
            unreachable!()
        };
        let declared = self.items.trait_of(trait_id);
        if index >= declared.get().part_count() as usize {
            return None;
        }

        let family = declared.family(index as u32)?;
        let id = self.item.id().child(family.item().name());
        Some((family, self.items.trait_impl(id)))
    }
}

impl<'a> ClosedItems<'a> {
    ghost { from Rattle.types.specs.Internal.Readings use IsFutureAt };

    pub(super) fn future_of(self, function: ItemId) -> FutureRef<'a>
        requires { HasFuture self.items.now function }
        ensures { IsFutureAt self (future_id function) result }
    {
        let id = function.child("future");
        FutureRef {
            ty: self.data(id),
            polls: self.trait_impl(id.child("impl-Future")),
            drops: self.find_drop_impl(id),
        }
    }

    fn find_drop_impl(self, future: ItemId) -> Option<TraitImplRef<'a>>
        ensures {
            IfSome result
              λ it. IsChildOf self future (codes "impl-Drop") it.implementation.item
        }
    {
        self.find_trait_impl(self.get().find_child(future, "impl-Drop")?.id())
    }

    pub(super) fn find_trait_impl(self, id: ItemId) -> Option<TraitImplRef<'a>>
        ensures { IfSome result λ it. IsAt self id it.implementation.item }
    {
        match &self.find(id)?.kind() {
            KindRef::Impl(it) => it.with_trait(),
            _ => None,
        }
    }
}
