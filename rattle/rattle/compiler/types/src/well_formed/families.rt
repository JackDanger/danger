// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Looking families up as [`Items`](crate::Items) does, with a proof in place of each check.

ghost { from Rattle.types.specs.Closure.Closed use HasItsTypes };
ghost { from Rattle.types.specs.Families use IsFamily, IsFamilyAt, IsKindedAt };
ghost { from Rattle.types.specs.Internal.Viewing use seen };
ghost { from Rattle.types.specs.Checks.Kinds use IsListedFamily, asked_at, family_at, trait_in };
ghost { from Rattle.types.specs.Closure.Mentions use header_of };
ghost { from RattleLemmas.Options use IfSome, IsSome, IsSomeAnd, and_then as option_and_then };

use super::view::{View, parts_of};
use crate::family::position_of;
use crate::{Family, Head, Item, ItemKind, Parameter, Part};
use base::ItemId;

impl<'a> View<'a> {
    pub fn family(self, trait_id: ItemId, index: u32) -> Option<Family<'a>>
        ensures found { IfSome result (IsFamilyAt (seen self) trait_id index) }
        ensures complete {
            IsSome (option_and_then (seen self) (family_at (seen self) trait_id index))
            → IsSome result
        }
    {
        let outer = self.find(trait_id)?;
        let Part::Family(id) = parts_of(outer).get(index as usize)? else {
            return None;
        };
        Some(Family::new(self.find(*id)?, outer, index))
    }

    pub fn as_family(self, trait_id: ItemId) -> Option<Family<'a>>
        requires { IsKindedAt (seen self) trait_id }
        ensures found { IfSome result (IsFamily (seen self) trait_id) }
        ensures complete {
            IsSomeAnd
              (seen self trait_id)
              (λ it. (0 < it.generics.inherited) × IsListedFamily (seen self) it)
            → IsSome result
        }
    {
        let item = self.find(trait_id)?;
        let last_inherited = item.generics().inherited().checked_sub(1)?;
        let Parameter::Witness(bound) = item.generics().parameters().get(last_inherited as usize)?
        else {
            return None;
        };
        let Head::Bound {
            trait_id: outer,
            ..
        } = item.table().head_at(*bound)
        else {
            unreachable!()
        };
        let ItemKind::Trait(declared) = self.find(outer).unwrap().kind() else {
            unreachable!()
        };
        self.family(outer, position_of(declared, trait_id)?)
    }

    pub fn bounds_family(self, trait_id: ItemId) -> Option<Family<'a>>
        requires { IsKindedAt (seen self) trait_id }
        ensures found {
            IfSome result λ it. IsFamilyAt (seen self) it.outer.now.path.id it.index it
        }
        ensures outer {
            IfSome result λ it.
              IsSomeAnd
                (seen self trait_id)
                λ first. asked_at first (first.generics.inherited - 1) ≡ Some it.outer.now.path.id
        }
    {
        let first = self.as_family(trait_id)?;
        if first.has_type() {
            self.family(first.outer().id(), first.index() + 1)
        } else {
            None
        }
    }

    pub fn family_of_impl(self, item: &Item) -> Option<Family<'a>>
        requires kinded {
            IfSome
              (option_and_then (trait_in item.now.table) (header_of item.now.kind))
              (IsKindedAt (seen self))
        }
        requires types { HasItsTypes item.now }
        ensures found {
            IfSome result λ it.
              IsSomeAnd
                (option_and_then (trait_in item.now.table) (header_of item.now.kind))
                λ id. IsFamily (seen self) id it
        }
        ensures complete {
            IsSomeAnd
              (option_and_then
                (seen self)
                (option_and_then (trait_in item.now.table) (header_of item.now.kind)))
              (λ it. (0 < it.generics.inherited) × IsListedFamily (seen self) it)
            → IsSome result
        }
    {
        if let ItemKind::Impl(it) = item.kind()
            && let Head::Bound { trait_id, .. } = item.table().head_at(it.implements()?)
        {
            return self.as_family(trait_id);
        }
        None
    }
}
