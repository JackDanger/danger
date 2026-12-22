// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finding the [inner bounds](types::Trait::inner_bounds) on an associated type.

ghost { from Rattle.traits.specs.Assumptions use HasAssumption };
ghost { from Rattle.traits.specs.Solving use IsReady };
ghost { from Rattle.types.specs.Known use IsTrait };
ghost { from Rattle.types.specs.Table use Has };
ghost { from RattleLemmas.Quantifiers use All };

use super::{Assumed, bounds_on, has_supertrait, is_condition};
use crate::bounds::{argument_count, as_part};
use crate::check::type_bounds::is_on_own_type;
use crate::proved::{Solver, is_from_dyn};
use base::{ItemId, SmallVec};
use types::proved::Inference;
use types::{Items, LangItem, Part, Ty};

/// A witness, and the index of its part that shows an inner bound.
type InnerBound = (Ty, u32);

impl<'a> Solver<'a> {
    /// The inner bounds that may show the wanted trait of the associated type `subject` of `witness`.
    pub(super) fn inner_bounds(
        &self,
        inference: &Inference,
        witness: Ty,
        subject: u32,
        wanted: ItemId,
    ) -> SmallVec<InnerBound>
        requires ready { IsReady self.now inference.now }
        requires has { Has inference.now.table witness }
        ensures { All (λ it. Has inference.now.table it.0) result }
    {
        let (mut found, mut whole) = (SmallVec::new(), witness);
        while let Some((_, outer)) = as_part(inference, whole) {
            if let Some(shown) = self.trait_shown_by(inference, outer) {
                for &index in parts_toward(self.items(), shown, subject, wanted).as_slice() {
                    found.push((outer, index));
                }
            }
            whole = outer;
        }
        for &it in self.assumed() {
            it.add_shared(self.items(), inference, subject, wanted, &mut found);
        }
        found
    }
}

impl Assumed {
    /// In `S: Iterator + Show`, `S::Item` is taken from the first witness, and `Show` has it as a binding.
    fn add_shared(
        self,
        items: &Items,
        inference: &Inference,
        subject: u32,
        wanted: ItemId,
        found: &mut SmallVec<InnerBound>,
    )
        requires assumed { HasAssumption inference.now.table self × IsTrait items.now self.trait_id }
        requires has { All (λ it. Has inference.now.table it.0) found.old }
        ensures { All (λ it. Has inference.now.table it.0) found.new }
    {
        let declared = items.known_trait(self.trait_id);
        if !declared.inner_bounds().is_empty()
            && argument_count(inference, self.bound) < inference.children(self.bound).len()
            && !is_from_dyn(inference, self.witness)
        {
            for &index in parts_toward(items, self.trait_id, subject, wanted).as_slice() {
                if let Some(Part::Witness(bound)) = declared.parts().get(index as usize)
                    && !is_on_own_type(items, self.trait_id, *bound)
                {
                    found.push((self.witness, index));
                }
            }
        }
    }
}

/// A trait's inner bounds on any type's part `subject` that imply the wanted trait. For `Drop` each
/// condition counts, since the trait's users don't have to meet those.
fn parts_toward(items: &Items, trait_id: ItemId, subject: u32, wanted: ItemId) -> SmallVec<u32>
    requires { IsTrait items.now trait_id }
{
    let (inner, mut found) = (items.known_trait(trait_id).inner_bounds(), SmallVec::new());
    let is_drop = items.lang(LangItem::Drop) == Some(wanted);
    for &(index, shown) in bounds_on(items, trait_id, subject).as_slice() {
        if (inner.contains(&index) || (is_drop && is_condition(items, trait_id, index)))
            && (shown == wanted || has_supertrait(items, shown, wanted))
        {
            found.push(index);
        }
    }
    found
}
