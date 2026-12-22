// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which bounds have the same ghost members, if a header reaches one trait by two routes.

use super::members::reached_from;
use super::{HeadRef, ItemRef, KindRef, OwnerRef, PartRef, TraitImplRef, TraitRef, TypeRef};
use crate::{Head, ItemKind, LangItem};

impl<'a> TraitRef<'a> {
    /// A `Copy` type has a second impl of `Drop` and of `Clone`, so two routes to those may differ.
    pub fn shares_members(self) -> bool {
        self.get().has_contracts()
            && !matches!(self.item().lang(), Some(LangItem::Drop | LangItem::Clone))
    }

    /// Whether this part is a condition that no contracts in or below this trait could cite.
    /// A caller may assume the trait at a type that has an impl, so that bound shares only within itself.
    pub fn keeps_apart(self, index: usize) -> bool {
        match self.condition(index) {
            Some(of) => !self.shares_members() && !self.passes_on(of),
            None => false,
        }
    }

    /// This part's trait, if it is a *condition*, which is a bound on a parameter.
    fn condition(self, index: usize) -> Option<TraitRef<'a>> {
        match self.parts().get(index).copied() {
            Some(PartRef::Witness(bound))
                if !matches!(bound.subject.head(), Head::Parameter(0) | Head::Part(_)) => Some(
                bound.of,
            ),
            _ => None,
        }
    }

    /// Whether its bounds lead to a trait that shares its members, and those of a condition that this one implies.
    fn passes_on(self, condition: TraitRef<'a>) -> bool {
        let implied = reached_from(vec![condition]);
        for of in reached_from(vec![self]) {
            for index in 0..of.get().parts().len() {
                if of.shares_members()
                    && let Some(other) = of.condition(index)
                    && other.shares_members()
                    && is_among(other, implied.as_slice())
                {
                    return true;
                }
            }
        }
        false
    }

    /// The impls that may meet this part, if it is a condition that shares its members. They have no
    /// name and no generics, and their `Self` has this head.
    pub fn impls_for_condition(self, index: usize, head: Head) -> Vec<TraitImplRef<'a>> {
        let (items, mut found) = (self.item().items(), Vec::new());
        let of = match self.condition(index) {
            Some(of) if of.shares_members() => of,
            _ => return found,
        };

        for item in items.get().all() {
            let generics = item.generics();
            if matches!(item.kind(), ItemKind::Impl(_))
                && generics.parameters().is_empty()
                && generics.lifetimes().is_empty()
                && generics.levels().is_empty()
                && !item.is_named_impl()
                && let Some(it) = items.find_trait_impl(item.id())
                && it.bound.of.id() == of.id()
                && it.bound.subject.head() == head
                && !may_bring_generics(it.bound.ty)
            {
                found.push(it);
            }
        }
        found
    }
}

fn is_among(wanted: TraitRef<'_>, all: &[TraitRef<'_>]) -> bool {
    for of in all {
        if of.id() == wanted.id() {
            return true;
        }
    }
    false
}

/// A header is also generic over the contracts of the code in it, and over its types' ghost parameters.
fn may_bring_generics(header: TypeRef<'_>) -> bool {
    let mut pending = vec![header];
    while let Some(ty) = pending.pop() {
        match ty.head_ref() {
            HeadRef::Plain(Head::Function { .. } | Head::Dyn) => return true,
            HeadRef::Named(it) if it.takes_ghosts() => return true,
            HeadRef::Bound { of, .. } if !of.ghost_sources().is_empty() => return true,
            _ => {}
        }
        for child in ty.children() {
            pending.push(child);
        }
    }
    false
}

impl<'a> ItemRef<'a> {
    /// Whether the conditions in this parameter's bound may have their impls' members. Under
    /// `trait Finds<K: Ord>`, the `u8: Ord` of `Q: Finds<u8>` has, since a body passes that impl for it.
    /// A trait's bounds don't, nor a method's own in a table, since those are stated at any types.
    pub fn may_use_impls(self, parameter: u32) -> bool {
        let item = match self.hiding_function() {
            Some(function) => function.item(),
            None => self,
        };
        if matches!(item.first_unshared_parameter(), Some(first) if first <= parameter) {
            return false;
        }
        match item.kind() {
            KindRef::Function(it) => !matches!(it.owner(), OwnerRef::Trait(..)),
            KindRef::Impl(_) => true,
            _ => false,
        }
    }

    /// A call through a witness picks a method's own bounds without knowing its impl's. So the bounds from
    /// this parameter on share nothing with the earlier ones.
    pub fn first_unshared_parameter(self) -> Option<u32> {
        let KindRef::Function(function) = self.kind() else {
            return None;
        };
        let is_in_a_table = match function.owner() {
            OwnerRef::Trait(..) => true,
            OwnerRef::Impl(owner) => owner.trait_of().is_some(),
            _ => false,
        };
        if is_in_a_table {
            Some(self.generics().inherited())
        } else {
            None
        }
    }
}
