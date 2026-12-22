// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A handle for a [`Family`].

ghost { from Rattle.types.specs.Internal.Handles use IsHandleOn, IsInside, IsListed, id_of };
ghost { from Rattle.types.specs.Checks.Kinds use lifetime_count, parameter_count };
ghost { from Rattle.types.types use item-Part as Part };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Quantifiers use All };
ghost { from native.List use get_elem? as slice_get };

use super::{ClosedItems, ItemRef, KindRef, ParameterRef, PartRef, TraitRef, TypeRef};
use crate::family::position_of;
use crate::{Family, Head, LangItem, Lifetime, Part};
use base::ItemId;
use base::checked::to_u32;

#[derive(Clone, Copy)]
pub struct FamilyRef<'a> {
    of: TraitRef<'a>,
    family: Family<'a>,
    ghost is_family: { IsHandleOn family of.item },
}

impl<'a> FamilyRef<'a> {
    ghost { from Rattle.types.specs.Internal.Readings use IsParameterOf };

    pub fn as_trait(self) -> TraitRef<'a>
        ensures { result ≡ self.of }
    {
        self.of
    }

    pub fn get(self) -> Family<'a>
        ensures { result ≡ self.family }
    {
        self.family
    }

    pub fn item(self) -> ItemRef<'a>
        ensures { result ≡ self.of.item }
    {
        self.of.item()
    }

    pub fn index(self) -> u32
        ensures { result ≡ self.family.index }
    {
        self.family.index()
    }

    pub fn has_type(self) -> bool {
        self.family.has_type()
    }

    pub fn type_count(self) -> usize {
        self.family.type_count()
    }

    pub fn lifetime_count(self) -> usize
        ensures {
            lifetime_count self.family.outer.now + result
            ≡ lifetime_count self.of.item.item.now
        }
    {
        self.family.lifetime_count()
    }

    /// Those that an `Apply` gives.
    pub fn parameters(self) -> Vec<ParameterRef<'a>>
        ensures count {
            parameter_count self.family.outer.now + length result + 1
            ≡ parameter_count self.of.item.item.now
        }
        ensures item { All (IsParameterOf self.of.item) result }
    {
        let (mut others, _) = self.of.split_parameters();
        others.split_off(self.of.item().generics().inherited() as usize)
    }

    /// Each `T: 'a` of its `where`, for a parameter `T` of its trait, with the position of `'a` among its own
    /// lifetimes. Contracts ask for its bounds only where these hold.
    pub fn provisos(self) -> Vec<(TypeRef<'a>, u32)> {
        let (generics, mut found) = (self.item().generics(), Vec::new());
        let outer = self.item().items().find(self.family.outer().id());
        if !matches!(outer.map(|it| it.kind()), Some(KindRef::Trait(of)) if has_provisos(of)) {
            return found;
        }

        let first = to_u32(
            generics
                .lifetimes()
                .len()
                .saturating_sub(self.lifetime_count()),
        );
        for (ty, lifetime) in self.item().outliving_types() {
            if matches!(ty.head(), Head::Parameter(index) if index < generics.inherited())
                && let Lifetime::Declared(index) = lifetime
                && let Some(position) = index.checked_sub(first)
            {
                found.push((ty, position));
            }
        }
        found
    }

    /// MIR's table starts with the arguments that aren't markers, and then the outer witness.
    pub fn part_in_mir(self, index: u32) -> u32 {
        let arguments = self
            .parameters()
            .into_iter()
            .filter(|it| !is_marker(*it))
            .count();
        to_u32(to_u32(arguments) as usize + 1 + index as usize)
    }
}

impl<'a> ClosedItems<'a> {
    /// A trait, if it is a family.
    pub fn as_family(self, trait_id: ItemId) -> Option<FamilyRef<'a>>
        ensures {
            IfSome result λ it.
              (id_of it.of.item ≡ trait_id) × (it.of.item.items.items.now ≡ self.items.now)
        }
    {
        match self.find(trait_id)?.kind() {
            KindRef::Trait(it) => it.as_family(),
            _ => None,
        }
    }
}

impl<'a> TraitRef<'a> {
    /// One of its parts, if that is a family.
    pub fn family(self, index: u32) -> Option<FamilyRef<'a>>
        ensures {
            IfSome result λ it.
              (it.family.outer.now ≡ self.item.item.now)
              × (it.family.index ≡ index)
              × IsListed self.item.items it.of.item
        }
    {
        let Part::Family(id) = self.get().parts().get(index as usize)? else {
            return None;
        };
        Some(self.family_at(index, *id))
    }

    pub(super) fn family_at(self, index: u32, id: ItemId) -> FamilyRef<'a>
        requires { slice_get self.header.now.parts index ≡ Some (Part.Family id) }
        ensures outer { result.family.outer.now ≡ self.item.item.now }
        ensures index { result.family.index ≡ index }
        ensures listed { IsListed self.item.items result.of.item }
        ensures id { id_of result.of.item ≡ id }
    {
        let of = self.item().items().trait_of(id);
        let family = Family::new(of.item().get(), self.item().get(), index);
        FamilyRef { of, family }
    }

    /// The trait that it is a part of is the one that its last inherited parameter asks for.
    pub fn as_family(self) -> Option<FamilyRef<'a>>
        ensures {
            IfSome result λ it.
              (id_of it.of.item ≡ id_of self.item)
              × IsListed self.item.items it.of.item
              × IsInside self.item it.family.outer.now
        }
    {
        let item = self.item();
        let last_inherited = item.generics().inherited().checked_sub(1)?;
        let ParameterRef::Witness(bound) = *item.parameters().get(last_inherited as usize)? else {
            return None;
        };
        let outer = bound.of;

        Some(outer.family(position_of(outer.get(), item.id())?)?)
    }
}

impl<'a> TypeRef<'a> {
    /// Whether this is a `Binding` with arguments, as in `Item<'a> = &'a u8`.
    pub fn is_generic_binding(self) -> bool {
        matches!(self.head(), Head::Binding(_))
            && (!self.lifetimes().is_empty() || self.children().len() > 1)
    }
}

fn is_marker(parameter: ParameterRef<'_>) -> bool {
    matches!(parameter, ParameterRef::Witness(bound) if bound.of.get().is_marker())
}

/// A generic method can't pass provisos on to a closure. So a trait has none if one of its methods takes a closure over
/// such a type, or if they would only serve `Drop`, as a lending iterator's would.
fn has_provisos(of: TraitRef<'_>) -> bool {
    for method in of.methods() {
        for ty in method.item().types() {
            if is_applied_under_binder(ty) {
                return false;
            }
        }
    }
    for part in of.parts() {
        if matches!(part, PartRef::Family(it) if asks_more_than_drop(it)) {
            return true;
        }
    }
    false
}

fn is_applied_under_binder(ty: TypeRef<'_>) -> bool {
    for lifetime in ty.lifetimes() {
        if matches!((ty.head(), *lifetime), (Head::Apply(_), Lifetime::HigherRanked { .. })) {
            return true;
        }
    }
    false
}

fn asks_more_than_drop(family: FamilyRef<'_>) -> bool {
    for part in family.as_trait().parts() {
        if let PartRef::Witness(bound) = part
            && !bound.of.get().is_marker()
            && bound.of.item().lang() != Some(LangItem::Drop)
        {
            return true;
        }
    }
    false
}
