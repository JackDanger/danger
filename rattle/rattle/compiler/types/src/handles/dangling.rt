// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The type parameters for which a method of `Drop` asks no token, so that their lifetimes may have ended.
//!
//! Leaving a token out only strengthens a contract. A foreign `drop` asks none.

use super::{HeadRef, ItemRef, KindRef, OwnerRef, ParameterRef, TypeRef};
use crate::{DropUse, Head, LangItem, Lifetime, Origin};

impl<'a> ItemRef<'a> {
    /// Whether a type parameter, or the one that a witness is for, may hold a lifetime that has ended.
    pub fn may_be_dead(self, parameter: u32) -> bool {
        let KindRef::Function(function) = self.kind() else {
            return false;
        };
        if function.is_drop_test() {
            return true;
        }
        let is_drop = matches!(function.owner(), OwnerRef::Impl(owner)
            if owner.trait_of().is_some_and(|of| of.item().lang() == Some(LangItem::Drop)));
        // A future or a closure drops what it holds at known types.
        if !is_drop || function.is_of_closure() || self.hiding_function().is_some() {
            return false;
        }

        let Some(dropped) = self.dropped_type() else {
            return true;
        };
        // A drop may ignore a witness whose bound names nothing that dangles. Its types last all the same.
        !matches!(dropped.head(), Head::Named(_))
            || self.dangling_use(parameter).is_some()
                && self.dangling_parameters().contains(&parameter)
            || self.bound_may_dangle(parameter)
    }

    /// Whether a `Drop` impl's method takes a bound to hold only for the call, and asks no token for its types.
    ///
    /// A derived one only drops its fields, so for it just the bound's subject counts.
    pub fn bound_may_dangle(self, witness: u32) -> bool {
        if self.is_of_written_drop() {
            self.dangling_parameters().contains(&witness)
        } else {
            self.dangling_subject(witness).is_some()
        }
    }

    /// Whether a witness is for an associated type of a bound that no field's drop reaches.
    pub fn is_beside_fields(self, witness: u32) -> bool {
        let Some(ParameterRef::Witness(bound)) = self.parameters().get(witness as usize).copied()
        else {
            return false;
        };
        let mut walk = bound.subject.parts();
        while let Some(part) = walk.next() {
            match part.head() {
                Head::Part(_) => {}
                Head::Parameter(root) => {
                    return bound.subject.head() != part.head() && self.dangling_use(root).is_some();
                }
                _ => return false,
            }
        }
        false
    }

    pub fn is_of_written_drop(self) -> bool {
        if let KindRef::Function(function) = self.kind()
            && let OwnerRef::Impl(owner) = function.owner()
        {
            return matches!(owner.get().origin(), Origin::Written) && self.dropped_type().is_some();
        }
        false
    }

    /// The types that a `Drop` impl's method ignores or only drops, and the bounds that mention what may dangle.
    pub fn dangling_parameters(self) -> Vec<u32> {
        let (mut found, mut index) = (Vec::new(), 0u32);
        if self.dropped_type().is_none() {
            return found;
        }

        let lifetimes = self.dangling_lifetimes();
        for parameter in self.parameters() {
            let may_dangle = match parameter {
                ParameterRef::Type(_) => self.dangling_use(index).is_some(),
                ParameterRef::Witness(bound) => bound_mentions(bound.ty, &found, &lifetimes),
                _ => false,
            };
            if may_dangle {
                found.push(index);
            }
            index = index.saturating_add(1);
        }
        found
    }

    /// What a `Drop` impl's method does with a parameter, if it ignores or only drops it.
    pub(super) fn dangling_use(self, parameter: u32) -> Option<DropUse> {
        let dropped = self.dropped_type()?;
        let HeadRef::Named(data) = dropped.head_ref() else {
            return None;
        };

        let mut slot = dropped.lifetimes().len();
        for child in dropped.children() {
            if matches!(child.head(), Head::Parameter(index) if index == parameter) {
                return match *data.get().drop_uses().get(slot)? {
                    DropUse::Uses => None,
                    other => Some(other),
                };
            }
            slot = slot.saturating_add(1);
        }
        None
    }
}

/// A binding doesn't count, since a destructor's mark on what one names is ignored.
fn bound_mentions(bound: TypeRef<'_>, parameters: &[u32], lifetimes: &[u32]) -> bool {
    for argument in bound.children() {
        if !matches!(argument.head(), Head::Binding(_))
            && mentions(argument, parameters, lifetimes)
        {
            return true;
        }
    }
    has_lifetime(bound, lifetimes)
}

fn mentions(ty: TypeRef<'_>, parameters: &[u32], lifetimes: &[u32]) -> bool {
    let mut walk = ty.parts();
    while let Some(part) = walk.next() {
        if matches!(part.head(), Head::Parameter(index) if parameters.contains(&index))
            || has_lifetime(part, lifetimes)
        {
            return true;
        }
    }
    false
}

fn has_lifetime(ty: TypeRef<'_>, lifetimes: &[u32]) -> bool {
    for lifetime in ty.lifetimes() {
        if matches!(lifetime, Lifetime::Declared(index) if lifetimes.contains(index)) {
            return true;
        }
    }
    false
}
