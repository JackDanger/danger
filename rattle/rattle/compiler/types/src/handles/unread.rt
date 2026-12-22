// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `dyn Parser<S>` doesn't say which impl meets `S: Source`, and so not what that bound's associated types are.
//! That doesn't matter unless a method's header reads the bound.

use super::{PartRef, ShapeRef, TraitRef, TypeRef};
use crate::Head;

impl<'a> TraitRef<'a> {
    /// Whether a method's signature has a part of a bound on something other than `Self`, or that bound's witness.
    pub fn methods_read_a_bound(self) -> bool {
        for method in &self.methods() {
            let mut walk = method.ty().parts();
            while let Some(ty) = walk.next() {
                if leaves_self(self, ty) {
                    return true;
                }
            }
        }
        false
    }
}

/// Whether the type is reached from the trait's witness through such a bound.
fn leaves_self(own: TraitRef<'_>, mut ty: TypeRef<'_>) -> bool {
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
            Some(PartRef::Witness(bound)) if bound.subject.head() == Head::Parameter(0) => {
                of = bound.of
            }
            Some(PartRef::Family(family)) => of = family.as_trait(),
            Some(PartRef::Type(_)) => return false,
            _ => return true,
        }
    }
    false
}
