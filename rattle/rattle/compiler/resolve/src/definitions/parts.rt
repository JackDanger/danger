// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a finished trait has.

ghost { from Rattle.resolve.specs.Terms use HasTrait };
ghost { from Rattle.types.specs.Closure.Closed use HasTraits };
ghost { from RattleLemmas.Options use IfSome };

use crate::Error;
use crate::definitions::supertraits::{Parts, Supertraits};
use crate::definitions::{Definitions, bound_on_self};
use base::{ItemId, checked};
use types::{Part, Sort, Trait};
use walk::Seen;

impl Definitions {
    pub(crate) fn finished_trait(&self, id: ItemId) -> Result<&Trait, Error>
        requires { HasTrait self.now.items id }
    {
        self.check_finished(id)?;
        Ok(self.items.present_trait(id))
    }

    pub(crate) fn check_finished(&self, id: ItemId) -> Result<(), Error> {
        if self.unfinished.contains(&id) {
            Err(Error::Unavailable)
        } else {
            Ok(())
        }
    }

    /// The index of one of the trait's own associated types.
    pub(crate) fn part_named(&self, trait_id: ItemId, name: &str) -> Option<u32>
        requires { HasTrait self.now.items trait_id }
    {
        let parts = self.items.present_trait(trait_id).parts();
        for index in 1..parts.len() {
            let is_named = match &parts[index] {
                Part::Type(own) => own.as_str() == name,
                // Whatever names a family waits until that is defined.
                Part::Family(id) => *id == trait_id.child(name)
                    && !matches!(self.items.find(*id), Some(family) if family.name() != name),
                Part::Witness(_) => false,
            };
            if is_named {
                return Some(checked::to_u32(index));
            }
        }
        None
    }

    /// The trait of a part, if that part is a bound on `Self`.
    pub(crate) fn supertrait(&self, trait_id: ItemId, index: u32) -> Option<ItemId>
        requires given { HasTrait self.now.items trait_id }
        requires traits { HasTraits self.now.items }
        ensures { IfSome result (HasTrait self.now.items) }
    {
        let item = self.items.present(trait_id);
        let (id, bound) = self.items.part_bound(item, index as usize)?;
        bound_on_self(item.table(), &Part::Witness(bound))?;
        Some(id)
    }

    pub(crate) fn part_count(&self, trait_id: ItemId) -> u32
        requires { HasTrait self.now.items trait_id }
    {
        checked::to_u32(self.items.present_trait(trait_id).parts().len())
    }

    /// Whether `other` is the trait or one of its supertraits.
    pub(crate) fn implies(&self, trait_id: ItemId, other: ItemId) -> bool
        requires given { HasTrait self.now.items trait_id }
        requires traits { HasTraits self.now.items }
    {
        let mut walk = Supertraits::new(self, trait_id);
        while let Some(implied) = walk.next() {
            if implied == other {
                return true;
            }
        }
        false
    }

    /// Whether it or a supertrait has a part of this name, or may still get one.
    pub(crate) fn may_lead_to(&self, trait_id: ItemId, part: Option<&str>) -> bool
        requires given { HasTrait self.now.items trait_id }
        requires traits { HasTraits self.now.items }
    {
        let Some(name) = part else {
            return true;
        };
        let mut walk = Supertraits::new(self, trait_id);
        while let Some(implied) = walk.next() {
            if self.part_named(implied, name).is_some() || self.check_finished(implied).is_err() {
                return true;
            }
        }
        false
    }

    /// Whether it or a supertrait has an associated type, or is unsafe and has a ghost member.
    pub(crate) fn shapes_types(&self, trait_id: ItemId) -> Result<bool, Error>
        requires given { HasTrait self.now.items trait_id }
        requires traits { HasTraits self.now.items }
    {
        self.has_type_or_is_unsafe(trait_id, true)
    }

    /// Whether a trait may have named impls, and no type depends on which of them is chosen.
    pub(crate) fn only_chooses_code(&self, trait_id: ItemId) -> bool
        requires { HasTraits self.now.items }
    {
        matches!(self.items.find(trait_id), Some(item) if item.takes_named_impls())
            && self.items.has(trait_id, Sort::Trait)
            && self.has_associated_type(trait_id) == Ok(false)
    }

    pub(crate) fn has_associated_type(&self, trait_id: ItemId) -> Result<bool, Error>
        requires given { HasTrait self.now.items trait_id }
        requires traits { HasTraits self.now.items }
    {
        self.has_type_or_is_unsafe(trait_id, false)
    }

    fn has_type_or_is_unsafe(&self, trait_id: ItemId, unsafe_counts: bool) -> Result<bool, Error>
        requires given { HasTrait self.now.items trait_id }
        requires traits { HasTraits self.now.items }
    {
        if self.is_unsafe(trait_id)? && unsafe_counts {
            return Ok(true);
        }

        let mut walk = Parts::new(trait_id, 1..self.part_count(trait_id));
        let mut seen = Seen::new();
        while let Some((whole, index)) = walk.next_part() {
            let part = self.items.present_trait(whole).parts().get(index as usize);
            if matches!(part, Some(Part::Type(_) | Part::Family(_))) {
                return Ok(true);
            }
            if let Some(supertrait) = self.supertrait(whole, index)
                && seen.is_new(supertrait)
            {
                if self.is_unsafe(supertrait)? && unsafe_counts {
                    return Ok(true);
                }
                walk.enter(index, supertrait, 1..self.part_count(supertrait));
            }
        }
        Ok(false)
    }

    /// It is false for a marker and for a trait with no ghost member, even an unsafe one.
    pub(super) fn is_unsafe(&self, trait_id: ItemId) -> Result<bool, Error>
        requires { HasTrait self.now.items trait_id }
    {
        let declared = self.finished_trait(trait_id)?;
        Ok(
            declared.is_unsafe()
                && !declared.is_marker()
                && declared.ghosts() != types::GhostMembers::Absent,
        )
    }
}
