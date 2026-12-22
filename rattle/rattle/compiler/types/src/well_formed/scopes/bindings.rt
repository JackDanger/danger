// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Whether a bound's bindings fit its trait's parts.

ghost {
  from Rattle.types.specs.Internal.Viewing use BindsAtAll, BindsAtSome, IsLast, only_in, seen
};
ghost { from Rattle.types.specs.Checks.Kinds use Binds, BindsPart, HasOnly, TakesTypes, is_type };
ghost { from Rattle.types.specs.Table use Has, node_at };
ghost { from Rattle.types.types use item-Part as Part };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Quantifiers use All };
ghost { from RattleLemmas.Tests use IsTrue };

use super::In;
use crate::well_formed::view::{lifetime_count, parameter_count};
use crate::{Head, Item, Parameter, Part, Sort, Ty};
use base::ItemId;

impl In<'_> {
    pub(super) fn bind_parts(self, missing: u64, trait_id: ItemId, terms: &[Ty]) -> bool
        requires { All (Has self.table.now) terms.now }
        ensures {
            IsTrue result
            ↔ All
                (Binds
                  (seen self.view)
                  self.table.now self.generics.now missing trait_id)
                terms.now
        }
    {
        for it in terms {
            if !self.binds(missing, trait_id, *it) {
                return false;
            }
        }
        true
    }

    fn binds(self, missing: u64, trait_id: ItemId, ty: Ty) -> bool
        requires { Has self.table.now ty }
        ensures {
            IsTrue result
            ↔ Binds
                (seen self.view)
                self.table.now self.generics.now missing trait_id ty
        }
    {
        let (mut of, mut at) = (trait_id, ty);
        while let Some((inner, value)) = self.binding_inside(missing, of, at) {
            of = inner;
            at = value;
        }
        self.binds_last(missing, of, at)
    }

    /// The binding that this one gives to a supertrait, and that trait.
    fn binding_inside(self, missing: u64, trait_id: ItemId, ty: Ty) -> Option<(ItemId, Ty)>
        requires { Has self.table.now ty }
        ensures last {
            result ≡ None → IsLast (seen self.view) self.table.now trait_id ty
        }
        ensures inside {
            IfSome result λ it.
              BindsAtSome
                (seen self.view)
                self.table.now self.generics.now missing trait_id ty
              → BindsAtSome
                  (seen self.view)
                  self.table.now self.generics.now missing it.0 it.1
        }
        ensures around {
            IfSome result λ it.
              Has self.table.now it.1
              × (BindsAtAll
                    (seen self.view)
                    self.table.now self.generics.now missing it.0 it.1
                  → BindsAtAll
                      (seen self.view)
                      self.table.now self.generics.now missing trait_id ty)
        }
    {
        let Head::Binding(index) = self.table.head_at(ty) else {
            return None;
        };
        let value = self.value_of(ty)?;
        if self.is_binding(value)
            && let Some(Part::Witness(_)) = self.view.part_at(trait_id, index)
        {
            return Some((self.view.part_shows(trait_id, index)?, value));
        }
        None
    }

    /// It has no binding inside.
    fn binds_last(self, missing: u64, trait_id: ItemId, ty: Ty) -> bool
        requires { Has self.table.now ty }
        ensures sound {
            IsTrue result
            → BindsAtAll
                (seen self.view)
                self.table.now self.generics.now missing trait_id ty
        }
        ensures complete {
            IsLast (seen self.view) self.table.now trait_id ty
            → BindsAtSome
                (seen self.view)
                self.table.now self.generics.now missing trait_id ty
            → IsTrue result
        }
    {
        let Head::Binding(index) = self.table.head_at(ty) else {
            return false;
        };
        match self.view.part_at(trait_id, index) {
            Some(Part::Type(_)) =>
                matches!(self.value_of(ty), Some(value) if !self.is_binding(value)),
            Some(Part::Witness(_)) => {
                match (self.value_of(ty), self.view.part_shows(trait_id, index)) {
                    (Some(value), Some(inner)) => {
                        !self.is_binding(value) && self.shows_this(value, inner)
                    }
                    _ => false,
                }
            }
            Some(Part::Family(id)) => self.binds_family(missing, trait_id, index, *id, ty),
            None => false,
        }
    }

    /// The only child, if there is no lifetime either.
    fn value_of(self, ty: Ty) -> Option<Ty>
        requires { Has self.table.now ty }
        ensures only {
            IfSome result λ value. HasOnly (node_at self.table.now ty) λ it. it ≡ value
        }
        ensures has { IfSome result λ value. value.index < ty.index }
        ensures value { result ≡ only_in (node_at self.table.now ty) }
    {
        match self.table.children_at(ty) {
            &[value] if self.table.lifetimes_at(ty).is_empty() => Some(value),
            _ => None,
        }
    }

    fn binds_family(self, missing: u64, trait_id: ItemId, index: u32, id: ItemId, ty: Ty) -> bool
        requires { Has self.table.now ty }
        ensures {
            IsTrue result
            ↔ BindsPart
                (seen self.view)
                self.table.now self.generics.now
                (λ _ _. ⊥)
                missing trait_id index
                (node_at self.table.now ty)
                (Some (Part.Family id))
        }
    {
        let (lifetimes, children) = (self.table.lifetimes_at(ty), self.table.children_at(ty));
        if let Some(outer) = self.view.find(trait_id)
            && let Some(family) = self.view.find_a(Sort::Trait, id)
        {
            return lifetime_count(outer) + lifetimes.len() as u64 == lifetime_count(family)
                && parameter_count(outer) + children.len() as u64 == parameter_count(family)
                && takes_types(family)
                && (missing != 0 || children.len() == 1)
                && family.generics().inherited() as u64 == parameter_count(outer)
                && self.bind_nothing(children);
        }
        false
    }
}

fn takes_types(family: &Item) -> bool
    ensures { IsTrue result ↔ TakesTypes family.now }
{
    let (parameters, first) = (
        family.generics().parameters(),
        family.generics().inherited(),
    );
    for index in first as usize..parameters.len().saturating_sub(1) {
        if !is_type(&parameters[index]) {
            return false;
        }
    }
    true
}

fn is_type(parameter: &Parameter) -> bool
    ensures { result ≡ is_type parameter.now }
{
    matches!(*parameter, Parameter::Type(_))
}
