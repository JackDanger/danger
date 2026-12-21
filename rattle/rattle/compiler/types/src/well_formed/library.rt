// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Tests that the library has what lowering calls by name.

ghost { from Rattle.limits.specs.TheConstants use MAX_BUILT_IN_PARTS };
ghost { from Rattle.types.specs.Checks.Declarable use CallsTakeReceivers, TakesReceiver };
ghost { from Rattle.types.specs.Internal.Settling use HasParameter };
ghost { from Rattle.types.specs.Internal.Viewing use seen };
ghost { from Rattle.types.specs.Items use lang_id };
ghost { from Rattle.types.specs.Checks.Kinds use impl_shows };
ghost {
  from Rattle.types.specs.Checks.Settled use
    HasDropImpls, HasMethods, drop_impls, in_core_ops, tuple_drop
};
ghost { from RattleLemmas.Options use IfSome, IsSome };
ghost { from RattleLemmas.Quantifiers use All };
ghost { from RattleLemmas.Tests use IsTrue };

use super::settled::type_of;
use super::view::View;
use crate::{Item, ItemKind, LangItem};
use base::ItemId;
use limits::MAX_BUILT_IN_PARTS;

impl<'a> View<'a> {
    pub fn has_drop_impls(self, drop: ItemId) -> bool
        ensures {
            IsTrue result ↔ HasDropImpls (seen self) (lang_id self.items.now) drop
        }
    {
        self.has_methods(1, drop) && self.all_implement(Some(drop), &self.drop_impls())
    }

    pub fn calls_take_receivers(self) -> bool
        ensures {
            IsTrue result ↔ CallsTakeReceivers (seen self) (lang_id self.items.now)
        }
    {
        self.takes_receiver(self.lang(LangItem::Fn))
            & self.takes_receiver(self.lang(LangItem::FnMut))
            & self.takes_receiver(self.lang(LangItem::FnOnce))
    }

    /// Where lowering looks for the library's impls of `Drop`.
    pub fn drop_impls(self) -> Vec<ItemId>
        ensures { result ≡ drop_impls (lang_id self.items.now) }
    {
        let mut impls = Vec::with_capacity(MAX_BUILT_IN_PARTS as usize + 4);
        if let Some(id) = self.lang(LangItem::DropForMut) {
            impls.push(id);
        }
        if let Some(id) = self.lang(LangItem::DropForCopy) {
            impls.push(id);
        }
        impls.push(in_core_ops("impl-Drop-for-T-N".as_bytes()));
        impls.push(in_core_ops("impl-Drop-for-a-pin-mut-T".as_bytes()));
        for fewer in 0..MAX_BUILT_IN_PARTS as usize {
            impls.push(tuple_drop(fewer + 1));
        }
        impls
    }

    pub fn has_methods(self, count: usize, trait_id: ItemId) -> bool
        ensures { IsTrue result ↔ HasMethods (seen self) count trait_id }
    {
        if let Some(item) = self.find(trait_id)
            && let ItemKind::Trait(it) = item.kind()
        {
            return count <= it.methods().len();
        }
        false
    }

    fn takes_receiver(self, trait_id: Option<ItemId>) -> bool
        ensures { IsTrue result ↔ IfSome trait_id (TakesReceiver (seen self)) }
    {
        let Some(id) = trait_id else {
            return true;
        };
        if let Some(item) = self.find(id)
            && let ItemKind::Trait(it) = item.kind()
            && let Some(first) = it.methods().get(0)
            && let Some(method) = self.find(*first)
        {
            return has_parameter(method);
        }
        false
    }

    fn all_implement(self, trait_id: Option<ItemId>, impls: &[ItemId]) -> bool
        ensures {
            IsTrue result
            ↔ All
                (λ id. IsSome (seen self id) → impl_shows (seen self) id ≡ trait_id)
                impls.now
        }
    {
        for id in impls {
            if !self.implements_if_found(trait_id, *id) {
                return false;
            }
        }
        true
    }

    fn implements_if_found(self, trait_id: Option<ItemId>, id: ItemId) -> bool
        ensures {
            IsTrue result
            ↔ (IsSome (seen self id) → impl_shows (seen self) id ≡ trait_id)
        }
    {
        self.find(id).is_none() || self.impl_shows(id) == trait_id
    }
}

fn has_parameter(method: &Item) -> bool
    ensures { IsTrue result ↔ HasParameter method.now }
{
    let table = method.own_table();
    match type_of(method) {
        Some(ty) => 1 < table.children_at(ty).len(),
        None => false,
    }
}

/// The id of `core`'s `Drop` for a tuple type with this many parts. An impl is named by the words of its
/// header, and `tests/language/held_impls` checks these names.
pub fn tuple_drop(parts: usize) -> ItemId
    requires { parts ≤ MAX_BUILT_IN_PARTS }
    ensures { result ≡ tuple_drop parts }
{
    let longest = "impl-Drop-for-A-B-C-D-E-F-G-H-I-J-K-L-M-N-O-P-Q".as_bytes();
    in_core_ops(&longest[.."impl-Drop-for".len() + 2 * parts])
}

fn in_core_ops(name: &[u8]) -> ItemId
    ensures { result ≡ in_core_ops name.now }
{
    ItemId::root("core").child("ops").child_by_bytes(name)
}
