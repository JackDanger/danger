// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which bounds a contract assumes, and how it writes the members of one that has no variable for them.

use super::{ItemRef, ParameterRef, PartRef, TraitRef};
use crate::{GhostMembers, Head};
use std::collections::BTreeSet;

impl<'a> TraitRef<'a> {
    /// Whether contracts assume nothing of this part. It is a bound on one of the trait's parameters that leads
    /// back to the trait, so writing it out would never end. An item that needs that bound has its own.
    pub fn leaves_out(self, index: usize) -> bool {
        let Some(PartRef::Witness(first)) = self.parts().get(index).copied() else {
            return false;
        };
        if !matches!(first.subject.head(), Head::Parameter(it) if it > 0) {
            return false;
        }

        for of in reached_from(vec![first.of]) {
            if of.id() == self.id() {
                return true;
            }
        }
        false
    }

    fn assumed_parts(self) -> Vec<PartRef<'a>> {
        let (all, mut assumed) = (self.parts(), Vec::new());
        for index in 0..all.len() {
            if !self.leaves_out(index) {
                assumed.push(all[index]);
            }
        }
        assumed
    }

    /// Whether one definition gives its default members, with each bound below it at its own defaults. There
    /// is none if it has no bounds, or reaches a generic associated type or a ghost member with no default.
    pub fn has_defaults_below(self) -> bool {
        let (mut pending, mut seen, mut has_bounds) = (vec![self], BTreeSet::new(), false);
        while let Some(of) = pending.pop() {
            if of.get().has_family() || of.ghosts() == GhostMembers::SomeLackDefaults {
                return false;
            }
            for part in of.assumed_parts() {
                if let PartRef::Witness(bound) = part
                    && !bound.of.get().is_marker()
                    && seen.insert(bound.of.id())
                {
                    has_bounds = true;
                    pending.push(bound.of);
                }
            }
        }
        has_bounds
    }

    /// Whether neither it nor any bound below it has a method, a constant, a ghost member or a generic
    /// associated type.
    pub fn has_no_members(self) -> bool {
        let (mut pending, mut seen) = (vec![self], BTreeSet::new());
        while let Some(of) = pending.pop() {
            let declared = of.get();
            if !declared.methods().is_empty()
                || !of.constants().is_empty()
                || declared.ghosts() != GhostMembers::Absent
                || declared.has_family()
            {
                return false;
            }
            for part in of.parts() {
                if let PartRef::Witness(bound) = part
                    && !bound.of.get().is_marker()
                    && seen.insert(bound.of.id())
                {
                    pending.push(bound.of);
                }
            }
        }
        true
    }

    /// Whether a contract has room for its default members. Without that definition, they are applied to
    /// those of every bound below, so each such level about doubles what is written.
    pub fn can_spell_out_members(self) -> bool {
        let items = self.item().items();
        let (mut pending, mut left) = (
            vec![(self, 1u32, false)],
            items.get().limits().max_type_size(),
        );
        while let Some((of, copies, is_below_definition)) = pending.pop() {
            let Some(rest) = left.checked_sub(copies) else {
                return false;
            };
            left = rest;

            let is_defined = is_below_definition || of.has_defaults_below();
            let below = if is_defined {
                copies
            } else {
                copies.saturating_mul(2)
            };
            for part in of.assumed_parts() {
                match part {
                    PartRef::Witness(bound) if !bound.of.get().is_marker() => {
                        pending.push((bound.of, below, is_defined))
                    }
                    PartRef::Family(family) => pending.push((family.as_trait(), copies, false)),
                    _ => {}
                }
            }
        }
        true
    }
}

impl<'a> ItemRef<'a> {
    /// The parameter which says that `Self` has the trait that this is or is in.
    pub fn bound_by_own_trait(self) -> Option<usize> {
        let parameters = self.parameters();
        if !matches!(parameters.first(), Some(ParameterRef::Type(name)) if *name == "Self") {
            return None;
        }
        for (index, parameter) in parameters.iter().enumerate() {
            if let ParameterRef::Witness(bound) = parameter
                && matches!(bound.subject.head(), Head::Parameter(0))
            {
                return Some(index);
            }
        }
        None
    }

    /// Whether its bounds lead to another trait with the same name as this one.
    pub fn has_namesake(self, of: TraitRef<'a>) -> bool {
        let mut written = Vec::new();
        for parameter in self.parameters() {
            if let ParameterRef::Witness(bound) = parameter {
                written.push(bound.of);
            }
        }

        for other in reached_from(written) {
            if other.id() != of.id() && other.item().name() == of.item().name() {
                return true;
            }
        }
        false
    }
}

/// These traits, and all that their bounds lead to.
pub(super) fn reached_from<'a>(mut pending: Vec<TraitRef<'a>>) -> Vec<TraitRef<'a>> {
    let (mut reached, mut seen) = (Vec::new(), BTreeSet::new());
    while let Some(of) = pending.pop() {
        if !seen.insert(of.id()) {
            continue;
        }
        reached.push(of);
        for part in of.parts() {
            if let PartRef::Witness(bound) = part {
                pending.push(bound.of);
            }
        }
    }
    reached
}

impl<'a> crate::FunctionRef<'a> {
    /// Whether a trait's method is `target`, or has an own bound with a generic method that leads to it. The
    /// own bounds of `target` leave out each such method, or else a bound would have to contain itself.
    pub fn leads_to(self, target: crate::FunctionRef<'_>) -> bool {
        let (mut pending, mut seen) = (Vec::new(), BTreeSet::new());
        self.add_own_bounds(&mut pending);
        while let Some(of) = pending.pop() {
            if !seen.insert(of.id()) {
                continue;
            }
            for method in of.methods() {
                if method.id() == target.id() {
                    return true;
                }
                method.add_own_bounds(&mut pending);
            }
            for part in of.parts() {
                if let PartRef::Witness(bound) = part {
                    pending.push(bound.of);
                }
            }
        }
        self.id() == target.id()
    }

    fn add_own_bounds(self, traits: &mut Vec<TraitRef<'a>>) {
        let inherited = self.item().generics().inherited() as usize;
        for parameter in self.item().parameters().into_iter().skip(inherited) {
            if let crate::ParameterRef::Witness(bound) = parameter {
                traits.push(bound.of);
            }
        }
    }

    /// The trait's method that this is or implements.
    pub fn in_its_trait(self) -> Option<crate::FunctionRef<'a>> {
        let of = match self.owner() {
            crate::OwnerRef::Trait(..) => return Some(self),
            crate::OwnerRef::Impl(owner) => owner.trait_of()?,
            _ => return None,
        };
        for method in of.methods() {
            if method.item().name() == self.item().name() {
                return Some(method);
            }
        }
        None
    }
}
