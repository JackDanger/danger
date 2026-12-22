// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The methods that a `dyn`'s type says nothing of.

use super::{FunctionRef, OwnerRef, PartRef, ShapeRef, TraitRef, TypeRef};
use crate::Head;

impl<'a> FunctionRef<'a> {
    /// Whether a `dyn` can have a contract for a trait's method. It has no name for the method's own generics, or
    /// for a witness that it hides, and it may hide a type that isn't `'static`.
    pub fn is_stated_by_a_dyn(self) -> bool {
        !self.has_own_generics() && !self.keeps_own_witness() && !self.needs_static_self()
    }

    pub(super) fn has_own_generics(self) -> bool {
        let generics = self.item().generics();
        generics.parameters().len() > generics.inherited() as usize
    }

    /// Whether a type in a trait's method's signature takes the trait's witness, as `View<Self>` may, or that of
    /// one of its bounds.
    pub fn keeps_own_witness(self) -> bool {
        let OwnerRef::Trait(own, _) = self.owner() else {
            return false;
        };
        let mut walk = self.ty().parts();
        while let Some(ty) = walk.next() {
            if takes_own_witness(own, ty) {
                return true;
            }
        }
        false
    }
}

fn takes_own_witness(own: TraitRef<'_>, ty: TypeRef<'_>) -> bool {
    // These only lead to one of its parts.
    if matches!(ty.head(), Head::Part(_) | Head::Apply(_)) {
        return false;
    }
    for argument in ty.children() {
        if is_own_witness(own, argument) {
            return true;
        }
    }
    false
}

/// A marker's doesn't count, since MIR passes nothing for it.
fn is_own_witness(own: TraitRef<'_>, mut ty: TypeRef<'_>) -> bool {
    let mut route = Vec::new();
    while let ShapeRef::Part(index, outer) | ShapeRef::Apply(index, outer) = ty.shape() {
        route.push(index);
        ty = outer;
    }

    // The trait's last parameter is its witness.
    let count = own.item().generics().parameters().len();
    if !matches!(ty.head(), Head::Parameter(index) if (index as usize).saturating_add(1) == count) {
        return false;
    }

    let mut of = own;
    while let Some(index) = route.pop() {
        match of.parts().get(index as usize).copied() {
            Some(PartRef::Witness(bound)) => of = bound.of,
            Some(PartRef::Family(family)) => of = family.as_trait(),
            _ => return false,
        }
    }
    !of.get().is_marker()
}
