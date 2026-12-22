// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Look-ups that take a proof that there is such an item.

ghost { from Rattle.types.specs.Closure.Closed use HasItsTraits, HasTraits, IsClosed, sort_at };
ghost {
  from Rattle.types.specs.Known use
    IsData, IsFunction, IsImpl, IsIn, IsItem, IsTrait, KnowsDefinition, KnowsImpl, KnowsTrait,
    table_at
};
ghost { from Rattle.types.specs.Closure.Mentions use sort_of };
ghost { from Rattle.types.specs.Ranges use HasParts };
ghost { from Rattle.types.specs.Table use Has };
ghost { from Rattle.types.types use closed-Sort as Sort };
ghost { from RattleLemmas.Options use IsSome };

use crate::closed::Sort;
use crate::items::{Edit, Items};
use crate::{Definition, Impl, Item, ItemKind, Signature, Trait};
use base::ItemId;

impl Items {
    #[inline]
    pub fn known(&self, id: ItemId) -> &Item
        requires { IsItem self.now id }
        ensures id { result.now.path.id ≡ id }
        ensures known { IsIn self.now result.now }
        ensures traits { HasTraits self.now → HasItsTraits self.now result.now }
    {
        self.find_known(id).unwrap()
    }

    pub fn known_definition(&self, id: ItemId) -> &Definition
        requires { IsData self.now id }
        ensures { KnowsDefinition self.now id result.now }
    {
        let ItemKind::Type(it) = self.known(id).kind() else {
            unreachable!()
        };
        it
    }

    pub fn known_trait(&self, id: ItemId) -> &Trait
        requires { IsTrait self.now id }
        ensures { KnowsTrait self.now id result.now }
    {
        let ItemKind::Trait(it) = self.known(id).kind() else {
            unreachable!()
        };
        it
    }

    pub fn known_impl(&self, id: ItemId) -> &Impl
        requires { IsImpl self.now id }
        ensures { KnowsImpl self.now id result.now }
    {
        let ItemKind::Impl(it) = self.known(id).kind() else {
            unreachable!()
        };
        it
    }

    pub fn known_signature(&self, id: ItemId) -> &Signature
        requires { IsFunction self.now id }
        ensures { Has (table_at self.now id) result.now.ty }
    {
        let ItemKind::Function(it) = self.known(id).kind() else {
            unreachable!()
        };
        it
    }

    /// For this and those below, the items needn't be closed.
    #[inline]
    pub fn present(&self, id: ItemId) -> &Item
        requires { IsSome (sort_at self.now id) }
        ensures id { result.now.path.id ≡ id }
        ensures kind { sort_at self.now id ≡ Some (sort_of result.now.kind) }
        ensures table { table_at self.now id ≡ result.now.table }
        ensures known { IsClosed self.now → IsIn self.now result.now }
        ensures traits { HasTraits self.now → HasItsTraits self.now result.now }
    {
        self.find_known(id).unwrap()
    }

    pub fn present_definition(&self, id: ItemId) -> &Definition
        requires { sort_at self.now id ≡ Some Sort.Data }
    {
        let ItemKind::Type(it) = self.present(id).kind() else {
            unreachable!()
        };
        it
    }

    pub fn present_trait(&self, id: ItemId) -> &Trait
        requires { sort_at self.now id ≡ Some Sort.Trait }
        ensures { HasParts (table_at self.now id) result.now.parts }
    {
        let ItemKind::Trait(it) = self.present(id).own_kind() else {
            unreachable!()
        };
        it
    }

    pub fn present_impl(&self, id: ItemId) -> &Impl
        requires { sort_at self.now id ≡ Some Sort.Impl }
        ensures { Has (table_at self.now id) result.now.self_ty }
    {
        let ItemKind::Impl(it) = self.present(id).own_kind() else {
            unreachable!()
        };
        it
    }
}
