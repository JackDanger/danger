// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Generic associated types.
//!
//! `type Of<'a, T: Clone>: Bound` becomes two hidden traits, called families, and each impl has a hidden
//! impl of both. A family has the generics that a method would, and then its own witness.
//!
//! - The first has the type as its one associated type. Like a struct, it takes only the witnesses
//!   that a type can depend on.
//! - The second has a witness for each bound. It takes the same arguments, and then a witness for each
//!   other `where` clause.
//!
//! So `F::Of<'a, u8>` is a part of the first family's witness, which is a [`Head::Apply`].

ghost { from Rattle.base.specs.Item use child_id };
ghost {
  from Rattle.types.specs.Closure.Closed use HasGenerics, HasItsTraits, HasTraits, IsClosed, sort_at
};
ghost { from Rattle.types.specs.Families use arguments_of, is_family, outer_impl, promises };
ghost { from Rattle.types.specs.Items use name_of };
ghost { from Rattle.types.specs.Checks.Kinds use is_binding, lifetime_count };
ghost { from Rattle.types.specs.Known use IsIn, IsTrait };
ghost { from Rattle.types.specs.Closure.Mentions use outliving };
ghost { from Rattle.types.specs.Ranges use HasBounds };
ghost { from Rattle.types.specs.Table use Has, HasAny, node_at };
ghost { from Rattle.types.types use closed-Sort as Sort, item-Part as Part };
ghost { from RattleLanguage.Options use find };
ghost { from RattleLemmas.Options use IfSome, IsSome };
ghost { from RattleLemmas.Quantifiers use All };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from native.List use get_elem? as slice_get };
ghost { from std.Option use map as option_map };

use crate::{Head, Item, ItemKind, Items, Outlives, Parameter, Part, Sort, Table, Ty};
use base::ItemId;

/// The part of the first family that is the type.
pub const FAMILY_TYPE: u32 = 1;

#[derive(Clone, Copy)]
pub struct Family<'a> {
    item: &'a Item,
    outer: &'a Item,
    index: u32,
}

impl<'a> Family<'a> {
    pub(crate) fn new(item: &'a Item, outer: &'a Item, index: u32) -> Self
        ensures item { result.item.now ≡ item.now }
        ensures outer { result.outer.now ≡ outer.now }
        ensures index { result.index ≡ index }
    {
        Family { item, outer, index }
    }

    pub fn item(self) -> &'a Item
        ensures { result.now ≡ self.item.now }
    {
        self.item
    }

    pub fn id(self) -> ItemId
        ensures { result ≡ self.item.now.path.id }
    {
        self.item.id()
    }

    /// The trait that it is written in.
    pub fn outer(self) -> &'a Item
        ensures { result.now ≡ self.outer.now }
    {
        self.outer
    }

    /// Among that trait's parts.
    pub fn index(self) -> u32
        ensures { result ≡ self.index }
    {
        self.index
    }

    /// Whether it is the first of the two.
    pub fn has_type(self) -> bool {
        match self.item.kind() {
            ItemKind::Trait(it) =>
                matches!(it.parts().get(FAMILY_TYPE as usize), Some(Part::Type(_))),
            _ => false,
        }
    }

    /// Those that an `Apply` gives, which are types and then witnesses.
    pub fn parameters(self) -> &'a [Parameter]
        ensures { HasGenerics self.item.now → HasBounds self.item.now.table result.now }
    {
        let all = self.item.generics().parameters();
        let (start, end) = (
            self.item.generics().inherited() as usize,
            all.len().saturating_sub(1),
        );
        all.get(start..end).unwrap_or(all)
    }

    pub fn type_count(self) -> usize {
        self.parameters()
            .iter()
            .filter(|it| matches!(it, Parameter::Type(_)))
            .count()
    }

    pub fn lifetime_count(self) -> usize
        ensures {
            result ≡ lifetime_count self.item.now - lifetime_count self.outer.now
        }
    {
        let inherited = self.outer.generics().lifetimes().len();
        self.item
            .generics()
            .lifetimes()
            .len()
            .saturating_sub(inherited)
    }

    /// Whether this is a bound on the type, as in `type Of<'a>: 'a`, and not a `where` clause.
    pub fn promises(self, outlives: Outlives) -> bool
        requires { HasAny self.item.now.table (outliving outlives) }
        ensures { result ≡ promises self.item.now outlives }
    {
        let table = self.item.table();
        if let Outlives::Type(ty, _) = outlives
            && let &[witness] = table.children_at(ty)
            && let Head::Parameter(index) = table.head_at(witness)
        {
            return index as usize + 1 == self.item.generics().parameters().len();
        }
        false
    }

    /// The hidden impl in an impl of the outer trait.
    pub fn impl_in(self, outer_impl: ItemId) -> ItemId
        ensures { result ≡ child_id outer_impl (name_of self.item.now) }
    {
        outer_impl.child(self.item.name())
    }

    /// The reverse, for one of this family's impls.
    pub fn outer_impl(self, hidden: &Item) -> Option<ItemId>
        ensures { result ≡ outer_impl self.item.now hidden.now }
    {
        outer_impl(self.item, hidden)
    }

    /// What an `Apply` would have as its children, in the table of one of this family's impls.
    pub fn arguments_of<'b>(self, hidden: &'b Item) -> Option<&'b [Ty]>
        ensures value {
            option_map (λ it. it.now) result ≡ arguments_of self.item.now hidden.now
        }
        ensures has { IfSome result λ it. All (Has hidden.now.table) it.now }
    {
        arguments_of(self.item, hidden)
    }
}

pub(crate) fn outer_impl(family: &Item, hidden: &Item) -> Option<ItemId>
    ensures { result ≡ outer_impl family.now hidden.now }
{
    match hidden
        .table()
        .head_at(*arguments_of(family, hidden)?.first()?)
    {
        Head::Impl(id) => Some(id),
        _ => None,
    }
}

fn arguments_of<'b>(family: &Item, hidden: &'b Item) -> Option<&'b [Ty]>
    ensures value { option_map (λ it. it.now) result ≡ arguments_of family.now hidden.now }
    ensures has { IfSome result λ it. All (Has hidden.now.table) it.now }
{
    let ItemKind::Impl(it) = hidden.kind() else {
        return None;
    };
    let generics = family.generics();
    let (start, end) = (
        generics.inherited().checked_sub(1)? as usize,
        generics.parameters().len().checked_sub(1)?,
    );
    hidden
        .own_table()
        .children_at(it.implements()?)
        .get(start..end)
}

impl Items {
    /// A part of a trait, if that is a family.
    pub fn family(&self, trait_id: ItemId, index: u32) -> Option<Family<'_>>
        ensures keeps {
            IfSome result (λ it.
              (sort_at self.now it.item.now.path.id ≡ Some Sort.Trait)
              × (IsClosed self.now → IsIn self.now it.item.now))
        }
        ensures traits {
            HasTraits self.now → IfSome result (λ it. HasItsTraits self.now it.item.now)
        }
    {
        let outer = self.find_known(trait_id)?;
        if let ItemKind::Trait(it) = outer.kind()
            && let Some(Part::Family(id)) = it.parts().get(index as usize)
            && self.has(*id, Sort::Trait)
        {
            return Some(Family {
                item: self.find_known(*id)?,
                outer,
                index,
            });
        }
        None
    }

    /// A trait, if it is a family.
    pub fn as_family(&self, trait_id: ItemId) -> Option<Family<'_>>
        ensures keeps { IfSome result (λ it. IsClosed self.now → IsIn self.now it.item.now) }
        ensures traits {
            HasTraits self.now → IfSome result (λ it. HasItsTraits self.now it.item.now)
        }
        ensures sort {
            IfSome result (λ it. sort_at self.now it.item.now.path.id ≡ Some Sort.Trait)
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
        } = item.own_table().head_at(*bound)
        else {
            return None;
        };

        // Closing the items reports it otherwise.
        if !self.has(outer, Sort::Trait) {
            return None;
        }

        self.family(outer, position_of(self.present_trait(outer), trait_id)?)
    }

    /// The second family, given the first.
    pub fn bounds_family(&self, trait_id: ItemId) -> Option<Family<'_>>
        ensures keeps {
            IfSome result (λ it.
              (sort_at self.now it.item.now.path.id ≡ Some Sort.Trait)
              × (IsClosed self.now → IsIn self.now it.item.now))
        }
        ensures traits {
            HasTraits self.now → IfSome result (λ it. HasItsTraits self.now it.item.now)
        }
    {
        let first = self.as_family(trait_id)?;
        if first.has_type() {
            self.family(first.outer.id(), first.index.checked_add(1)?)
        } else {
            None
        }
    }

    /// The trait whose parts are the bounds on this one's associated types.
    pub fn trait_with_bounds(&self, trait_id: ItemId) -> ItemId
        ensures { IsTrait self.now trait_id → IsTrait self.now result }
    {
        match self.bounds_family(trait_id) {
            Some(family) => family.id(),
            None => trait_id,
        }
    }

    /// The family that an item implements, if it is a hidden impl.
    pub fn family_of_impl(&self, item: &Item) -> Option<Family<'_>> {
        if let ItemKind::Impl(it) = item.kind()
            && let Head::Bound { trait_id, .. } = item.own_table().head_at(it.implements()?)
        {
            return self.as_family(trait_id);
        }
        None
    }
}

pub(crate) fn position_of(declared: &crate::Trait, family: ItemId) -> Option<u32>
    ensures found {
        IfSome result λ index.
          (slice_get declared.now.parts index ≡ Some (Part.Family family)) × (index < 4294967295)
    }
    ensures complete { IsSome (find (is_family family) declared.now.parts) → IsSome result }
{
    let parts = declared.parts();
    for index in 0..declared.part_count() {
        if let Part::Family(id) = &parts[index as usize]
            && *id == family
        {
            return Some(index);
        }
    }
    None
}

impl crate::Trait {
    /// Whether it declares a generic associated type itself.
    pub fn has_family(&self) -> bool {
        for part in self.parts() {
            if matches!(part, Part::Family(_)) {
                return true;
            }
        }
        false
    }
}

impl Item {
    /// The type that a hidden impl of the first family gives.
    pub fn family_type(&self) -> Option<Ty>
        ensures { HasAny self.now.table result }
    {
        let ItemKind::Impl(it) = self.kind() else {
            return None;
        };
        let last = *self.own_table().children_at(it.implements()?).last()?;
        match self.table().head_at(last) {
            Head::Binding(_) => self.table().children_at(last).first().copied(),
            _ => None,
        }
    }
}

impl Table {
    pub fn mentions_family_at(&self, ty: Ty) -> bool
        requires { Has self.now ty }
    {
        self.any_part(ty, |part| matches!(self.head_at(part), Head::Apply(_)))
    }

    /// Whether this is a `Binding` with arguments, as in `Item<'a> = &'a u8`.
    pub fn is_generic_binding_at(&self, ty: Ty) -> bool
        requires { Has self.now ty }
        ensures binding { IsTrue result → IsTrue (is_binding (node_at self.now ty).head) }
        ensures generic {
            IsTrue result
            → (0 < length (node_at self.now ty).lifetimes)
              ⊎ (1 < length (node_at self.now ty).children)
        }
        ensures value {
            let node = node_at self.now ty in
            IsTrue (is_binding node.head)
            → result ≡ (ltb 0 (length node.lifetimes) || ltb 1 (length node.children))
        }
    {
        matches!(self.head_at(ty), Head::Binding(_))
            && (!self.lifetimes_at(ty).is_empty() || self.children_at(ty).len() > 1)
    }
}
