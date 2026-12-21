// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What follows from a `where Self: 'static` on a trait's method.

use super::well_formed_parts;
use crate::handles::{FunctionRef, ItemRef, OwnerRef, ParameterRef, TypeRef};
use crate::{Head, Lifetime};

impl<'a> FunctionRef<'a> {
    /// Whether a bound has a trait's method only at a `'static` type, since it says `where Self: 'static`.
    /// One that a `dyn` calls through its table doesn't count, as any bound may have to make that `dyn`.
    pub fn needs_static_self(self) -> bool {
        let OwnerRef::Trait(of, _) = self.owner() else {
            return false;
        };
        says_self_is_static(self.item())
            && !says_self_is_static(of.item())
            && (self.has_own_generics() || !self.needs_only_a_table())
    }

    /// The arguments of a method's own bounds that its trait declares `'static`, whatever an impl puts there.
    /// Each is the index of a parameter, and a position in that bound.
    pub fn static_in_own_bounds(self) -> Vec<(usize, usize)> {
        let mut found = Vec::new();
        let Some(declared) = self.in_its_trait() else {
            return found;
        };
        let (first, own) = (
            declared.item().generics().inherited() as usize,
            self.item().generics().inherited() as usize,
        );

        for (offset, parameter) in declared.item().parameters().iter().skip(first).enumerate() {
            let ParameterRef::Witness(bound) = parameter else {
                continue;
            };
            for (position, argument) in bound.ty.children().enumerate() {
                if is_static_variable(declared.item(), argument) {
                    found.push((own.saturating_add(offset), position));
                }
            }
        }
        found
    }
}

/// For an impl's method, that each lifetime in its `Self` outlives `'static`.
pub(super) fn add_static_lifetimes(
    pairs: &mut Vec<(Lifetime, Lifetime)>,
    method: FunctionRef<'_>,
    subject: TypeRef<'_>,
) {
    if !matches!(method.in_its_trait(), Some(declared) if declared.needs_static_self()) {
        return;
    }
    for ty in well_formed_parts(vec![subject]) {
        for lifetime in ty.lifetimes() {
            if let Lifetime::Declared(_) = lifetime {
                pairs.push((Lifetime::Static, *lifetime));
            }
        }
    }
}

fn says_self_is_static(item: ItemRef<'_>) -> bool {
    for (ty, lifetime) in item.outliving_types() {
        if lifetime == Lifetime::Static && ty.head() == Head::Parameter(0) {
            return true;
        }
    }
    false
}

fn is_static_variable<'a>(item: ItemRef<'a>, variable: TypeRef<'a>) -> bool {
    for (ty, lifetime) in item.outliving_types() {
        if lifetime == Lifetime::Static && ty.is(variable) {
            return matches!(ty.head(), Head::Parameter(_) | Head::Part(_));
        }
    }
    false
}
