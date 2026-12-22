// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Tests of types and places.

ghost { from Rattle.body.specs.Ranges use EntryIn, HasType };
ghost { from Rattle.body.specs.Reading use read };
ghost {
  from Rattle.body.specs.Typing use
    Allows, HasField, IsDynAt, IsFree, IsTypedPlace, Shows, Takes, children_of, is_wide
};
ghost { from Rattle.types.specs.Internal.Viewing use seen };
ghost { from RattleLemmas.Options use IfSome, IsSome };
ghost { from RattleLemmas.Quantifiers use All };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from native.List use get_elem? as slice_get };

use super::Test;
use crate::place::Entry;
use crate::{Place, Step};
use types::{Head, ItemKind, Lifetime, Sort, Ty};

impl<'a> Test<'a> {
    #[inline]
    pub(super) fn shows(self, witness: Ty) -> bool
        requires { HasType (read self.of) witness }
        ensures { IsTrue result ↔ Shows (seen self.view) (read self.of) witness }
    {
        match self.scope().shows(witness) {
            Some(id) => self.view.is_plain(id),
            None => false,
        }
    }

    #[inline]
    pub(super) fn has_field(self, variant: u32, index: usize, ty: Ty) -> bool
        requires { HasType (read self.of) ty }
        ensures {
            IsTrue result ↔ HasField (seen self.view) (read self.of) variant index ty
        }
    {
        let table = self.of.table();
        match table.head_at(ty) {
            Head::Named(id) => {
                if let Some(item) = self.view.find_a(Sort::Data, id)
                    && let ItemKind::Type(it) = item.kind()
                    && let Some(its) = it.variants().get(variant as usize)
                {
                    return index < its.fields().len();
                }
                false
            }
            Head::Tuple => index < table.children_at(ty).len(),
            Head::Array => true,
            _ => false,
        }
    }

    #[inline]
    pub(super) fn is_wide(self, ty: Ty) -> bool
        requires { HasType (read self.of) ty }
        ensures { result ≡ is_wide (seen self.view) (read self.of) ty }
    {
        let table = self.of.table();
        matches!(table.head_at(ty), Head::Named(_))
            && !table.lifetimes_at(ty).is_empty()
            && !table.children_at(ty).is_empty()
    }

    /// The `dyn` that is this child of the type.
    pub(super) fn dyn_at(self, index: usize, ty: Ty) -> Option<Ty>
        requires { HasType (read self.of) ty }
        ensures has { IfSome result (HasType (read self.of)) }
        ensures is_dyn {
            IfSome result λ object. (slice_get (children_of (seen self.view) (read self.of) ty) index ≡ Some object)
              × IsDynAt (seen self.view) (read self.of) index (λ _. Unit {0}) ty
        }
        ensures complete {
            IsDynAt (seen self.view) (read self.of) index (λ _. Unit {0}) ty
            → IsSome result
        }
    {
        let table = self.of.table();
        let object = *table.children_at(ty).get(index)?;
        if matches!(table.head_at(object), Head::Dyn) && are_free(table.lifetimes_at(object)) {
            Some(object)
        } else {
            None
        }
    }

    pub(super) fn takes(self, count: usize, ty: Ty) -> bool
        requires { HasType (read self.of) ty }
        ensures { IsTrue result ↔ Takes (seen self.view) (read self.of) count ty }
    {
        let table = self.of.table();
        matches!(table.head_at(ty), Head::Function { .. })
            && table.children_at(ty).len().checked_sub(1) == Some(count)
    }

    pub(super) fn are_typed_places(self) -> bool
        ensures {
            IsTrue result
            ↔ All
                (IsTypedPlace (seen self.view) (read self.of))
                (read self.of).tables.places.entries
        }
    {
        let places = self.of.places();
        for index in 0..places.len() {
            if !self.is_typed_place(places.entry(Place::from_index(index))) {
                return false;
            }
        }
        true
    }

    #[inline]
    pub(super) fn is_typed_place(self, entry: &Entry) -> bool
        requires { EntryIn (read self.of) entry.now }
        ensures {
            IsTrue result ↔ IsTypedPlace (seen self.view) (read self.of) entry.now
        }
    {
        if !are_free(self.of.table().lifetimes_at(entry.ty)) {
            return false;
        }
        match entry.from {
            Some((parent, step)) => self.allows(step, self.of.places().ty(parent)),
            None => true,
        }
    }

    #[inline]
    fn allows(self, step: Step, parent: Ty) -> bool
        requires { HasType (read self.of) parent }
        ensures { IsTrue result ↔ Allows (seen self.view) (read self.of) step parent }
    {
        let head = self.of.table().head_at(parent);
        match step {
            Step::Deref => matches!(head, Head::Reference(_) | Head::Pointer { .. }),
            Step::Field(index) => self.has_field(0, index as usize, parent),
            Step::Payload { variant, index } => self.has_field(variant, index as usize, parent),
            Step::Element(_) => matches!(head, Head::Array) || self.is_wide(parent),
        }
    }
}

#[inline]
fn are_free(lifetimes: &[Lifetime]) -> bool
    ensures { IsTrue result ↔ All IsFree lifetimes.now }
{
    for it in lifetimes {
        if matches!(it, Lifetime::HigherRanked { .. }) {
            return false;
        }
    }
    true
}
