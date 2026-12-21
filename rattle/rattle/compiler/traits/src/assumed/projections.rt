// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The types and witnesses that are taken from an assumed witness.

ghost { from Rattle.traits.specs.Assumptions use AssumesTrait, HasAnyAssumption, HasAssumption };
ghost { from Rattle.types.specs.Closure.Closed use Knows };
ghost { from Rattle.types.specs.Known use AddsNothing, IsTrait, Keeps };
ghost { from Rattle.types.specs.Ranges use AddsGoals };
ghost { from Rattle.types.specs.Table use Has };

use super::Assumed;
use crate::bounds::trait_arguments;
use crate::families::inferred;
use types::proved::Inference;
use types::{Goal, Head, Items, Ty};

impl Assumed {
    /// One of its parts, as a type has it. `witness` is its own, as some goal has it.
    pub(crate) fn projection(&self, inference: &mut Inference, witness: Ty, index: u32) -> Ty
        requires has { Has inference.old.table witness }
        requires own { HasAssumption inference.old.table self.now }
        ensures keeps { AddsNothing inference.old.table inference.new.table }
        ensures has { Has inference.new.table result }
    {
        if self.is_under_binder {
            let lifetimes = inferred(self.taken as usize);
            inference.make(Head::Part(index), lifetimes.as_slice(), &[self.in_types])
        } else {
            inference.make(Head::Part(index), &[], &[witness])
        }
    }

    /// What `witness` shows, if it is taken from this one's witness. If `is_kept`, the result has
    /// `witness` itself, and not a copy.
    pub(super) fn shown_by_part(
        &self,
        items: &Items,
        inference: &mut Inference,
        witness: Ty,
        is_kept: bool,
        goals: &mut Vec<Goal>,
    ) -> Option<Assumed>
        requires has { Has inference.old.table witness }
        requires own { HasAssumption inference.old.table self.now }
        requires is_trait { IsTrait items.now self.now.trait_id }
        requires knows { Knows items.now inference.old.table }
        ensures keeps { Keeps items.now inference.old inference.new }
        ensures goals { AddsGoals inference.new.table goals.old goals.new }
        ensures has { HasAnyAssumption inference.new.table result }
        ensures is_trait { AssumesTrait items.now result }
    {
        match inference.head(witness) {
            Head::Part(index) if is_kept => {
                let shown = self.part(items, inference, index, goals)?;
                Some(shown.with_witness(inference, witness))
            }
            Head::Part(index) => self.part(items, inference, index, goals),
            Head::Apply(index) => self.family(items, inference, index, witness),
            _ => None,
        }
    }

    /// The same, with another copy of its witness.
    fn with_witness(self, inference: &Inference, copy: Ty) -> Assumed
        requires has { Has inference.now.table copy }
        requires own { HasAssumption inference.now.table self }
        ensures has { HasAssumption inference.now.table result }
        ensures same { result.trait_id ≡ self.trait_id }
    {
        let witness = inference.resolve(copy);
        Assumed { witness, ..self }
    }

    /// The bound that an `Apply` of the family with this index is a witness of.
    fn family(
        &self,
        items: &Items,
        inference: &mut Inference,
        index: u32,
        witness: Ty,
    ) -> Option<Assumed>
        requires has { Has inference.old.table witness }
        requires own { HasAssumption inference.old.table self.now }
        requires is_trait { IsTrait items.now self.now.trait_id }
        requires knows { Knows items.now inference.old.table }
        ensures keeps { Keeps items.now inference.old inference.new }
        ensures has { HasAnyAssumption inference.new.table result }
        ensures is_trait { AssumesTrait items.now result }
    {
        let trait_id = items.family(self.trait_id, index)?.id();
        let mut arguments = trait_arguments(
            inference,
            items.known(self.trait_id),
            self.bound,
            self.witness,
        );
        arguments.extend_from_slice(inference.children(witness).get(1..)?);

        let bound = inference.bound(items, trait_id, arguments.as_slice());
        Assumed::new(items, inference, bound, witness)
    }
}

/// Whether it is a part that names no lifetime.
pub(super) fn is_bare_part(inference: &Inference, ty: Ty) -> bool
    requires { Has inference.now.table ty }
{
    matches!(inference.head(ty), Head::Part(_)) && inference.lifetimes(ty).is_empty()
}
