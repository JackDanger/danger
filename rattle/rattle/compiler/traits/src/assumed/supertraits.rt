// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Adding the supertraits that follow from what is assumed.

ghost { from Rattle.traits.specs.Assumptions use AssumeTraits, HasAssumed, HasAssumption };
ghost { from Rattle.traits.specs.Solving use Continues, IsReady };
ghost { from Rattle.types.specs.Closure.Closed use Knows };
ghost { from Rattle.types.specs.Known use IsTrait, Keeps };
ghost { from Rattle.types.specs.Ranges use AddsGoals, HasBoth };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Quantifiers use All };

use crate::assumed::{Assumed, add, bounds_on};
use crate::bounds::{fixed_values, trait_arguments};
use crate::proved::Solver;
use crate::repeats::{Repeats, Set, leading_to};
use base::{ItemId, SmallVec, checked};
use types::proved::Inference;
use types::{Goal, Head, Items, Part, Ty};
use walk::Members;

impl Solver<'_> {
    /// A bound's direct supertraits, each with its witness. Unlike an assumption, they keep their binders.
    /// It is `None` if the bound has a binder itself, or one of them names a type that isn't known yet.
    pub fn supertraits(
        &self,
        inference: &mut Inference,
        bound: Ty,
        witness: Ty,
    ) -> Option<SmallVec<(Ty, Ty)>>
        requires ready { IsReady self.now inference.old }
        requires has { HasBoth inference.old.table bound witness }
        ensures keeps { Continues self.now inference.old inference.new }
        ensures has { IfSome result (All (λ it. HasBoth inference.new.table it.0 it.1)) }
    {
        if !matches!(inference.head(bound), Head::Bound { binds: 0, .. }) {
            return None;
        }
        let whole = Assumed::new(self.items(), inference, bound, witness)?;
        let mut found = SmallVec::new();
        for &(index, _) in bounds_on(self.items(), whole.trait_id, 0).as_slice() {
            found.push(self.declared_part(inference, whole, index)?);
        }
        Some(found)
    }

    fn declared_part(
        &self,
        inference: &mut Inference,
        whole: Assumed,
        index: u32,
    ) -> Option<(Ty, Ty)>
        requires ready { IsReady self.now inference.old }
        requires has { HasAssumption inference.old.table whole }
        requires is_trait { IsTrait self.now.items.now whole.trait_id }
        ensures keeps { Continues self.now inference.old inference.new }
        ensures has { IfSome result (λ it. HasBoth inference.new.table it.0 it.1) }
    {
        let (items, id) = (self.items(), whole.trait_id);
        let Part::Witness(declared) = items.known_trait(id).parts().get(index as usize)? else {
            return None;
        };
        let of = items.known(id);
        let arguments = trait_arguments(inference, of, whole.bound, whole.witness);

        let mut goals = inference.take_goals();
        let bound = inference.instantiate(of.table(), *declared, arguments.as_slice(), &mut goals);
        if !self.solve_fully(inference, goals) {
            return None;
        }
        Some((
            bound,
            inference.make(Head::Part(index), &[], &[whole.witness]),
        ))
    }
}

/// Whether `ancestor` is a supertrait of the trait, at any distance.
pub(crate) fn has_supertrait(items: &Items, trait_id: ItemId, ancestor: ItemId) -> bool
    requires { IsTrait items.now trait_id }
{
    let mut seen = SmallVec::from_slice(&[trait_id]);
    let (mut position, mut members) = (0, Members::new());
    while let Some(&current) = seen.as_slice().get(position) {
        for &(_, parent) in bounds_on(items, current, 0).as_slice() {
            if parent == ancestor {
                return true;
            }
            if !members.contains(seen.as_slice(), parent) {
                seen.push(parent);
            }
        }
        position += 1;
    }
    false
}

/// It leaves out repeats. This ends, since name resolution refuses a trait with endless or too many supertraits.
pub(crate) fn add_supertraits(
    items: &Items,
    inference: &mut Inference,
    assumed: &mut SmallVec<Assumed>,
    goals: &mut Vec<Goal>,
)
    requires traits { AssumeTraits items.now assumed.old }
    requires has { HasAssumed inference.old.table assumed.old }
    requires knows { Knows items.now inference.old.table }
    ensures keeps { Keeps items.now inference.old inference.new }
    ensures goals { AddsGoals inference.new.table goals.old goals.new }
    ensures traits { AssumeTraits items.now assumed.new }
    ensures has { HasAssumed inference.new.table assumed.new }
{
    add_supertraits_toward(items, inference, None, assumed, goals);
}

/// With a wanted trait, it adds only the supertraits on the way to that one.
pub(super) fn add_supertraits_toward(
    items: &Items,
    inference: &mut Inference,
    wanted: Option<ItemId>,
    assumed: &mut SmallVec<Assumed>,
    goals: &mut Vec<Goal>,
)
    requires traits { AssumeTraits items.now assumed.old }
    requires has { HasAssumed inference.old.table assumed.old }
    requires knows { Knows items.now inference.old.table }
    ensures keeps { Keeps items.now inference.old inference.new }
    ensures goals { AddsGoals inference.new.table goals.old goals.new }
    ensures traits { AssumeTraits items.now assumed.new }
    ensures has { HasAssumed inference.new.table assumed.new }
{
    let mut leading = match wanted {
        Some(id) => Some(leading_to(items, traits_of(assumed.as_slice()), id)),
        None => None,
    };
    let (mut position, mut repeats) = (0, Repeats::new());
    while position < assumed.len() {
        let current = assumed.as_slice()[position];
        let parts = new_supertraits(items, inference, current, &mut leading, &mut repeats);
        for &index in parts.as_slice() {
            add(assumed, current.part(items, inference, index, goals));
        }
        position += 1;
    }
}

/// The parts of a bound that a walk has to follow.
#[inline]
fn new_supertraits(
    items: &Items,
    inference: &Inference,
    assumed: Assumed,
    leading: &mut Option<Set<ItemId>>,
    repeats: &mut Repeats,
) -> SmallVec<u32>
    requires is_trait { IsTrait items.now assumed.trait_id }
    requires has { HasAssumption inference.now.table assumed }
{
    let subject = inference.resolve(assumed.subject);
    let mut parts = SmallVec::new();
    for &(index, id) in bounds_on(items, assumed.trait_id, 0).as_slice() {
        if is_on_the_way(leading, id)
            && (!repeats.is_repeat(items, id, subject)
                || !fixed_values(inference, assumed.bound, index).is_empty())
        {
            parts.push(index);
        }
    }
    parts
}

#[inline]
fn is_on_the_way(leading: &mut Option<Set<ItemId>>, trait_id: ItemId) -> bool {
    match leading {
        Some(traits) => traits.contains(trait_id),
        None => true,
    }
}

fn traits_of(assumed: &[Assumed]) -> Set<ItemId> {
    let mut traits = Set::new();
    for it in assumed {
        traits.insert(it.trait_id);
    }
    traits
}

/// The same bounds, and then every supertrait by a route from each of the item's witnesses.
pub(crate) fn with_each_start(
    items: &Items,
    inference: &mut Inference,
    assumed: &[Assumed],
) -> SmallVec<Assumed>
    requires traits { AssumeTraits items.now assumed.now }
    requires has { HasAssumed inference.old.table assumed.now }
    requires knows { Knows items.now inference.old.table }
    ensures keeps { Keeps items.now inference.old inference.new }
    ensures traits { AssumeTraits items.now result }
    ensures has { HasAssumed inference.new.table result }
{
    let mut all = SmallVec::from_slice(assumed);
    for &current in assumed {
        if let Head::Parameter(_) = inference.head(current.witness) {
            let mut own = SmallVec::new();
            add(&mut own, Some(current));
            add_supertraits(items, inference, &mut own, &mut Vec::new());
            all.extend_from_slice(own.as_slice());
        }
    }
    all
}

/// The same bounds, and then every bound that their traits declare. A supertrait comes again, so that a
/// repeat has its witness too.
pub(crate) fn with_parts(
    items: &Items,
    inference: &mut Inference,
    assumed: &[Assumed],
    goals: &mut Vec<Goal>,
) -> SmallVec<Assumed>
    requires traits { AssumeTraits items.now assumed.now }
    requires has { HasAssumed inference.old.table assumed.now }
    requires knows { Knows items.now inference.old.table }
    ensures keeps { Keeps items.now inference.old inference.new }
    ensures goals { AddsGoals inference.new.table goals.old goals.new }
    ensures traits { AssumeTraits items.now result }
    ensures has { HasAssumed inference.new.table result }
{
    let mut all = SmallVec::from_slice(assumed);
    for &current in assumed {
        for index in 0..checked::to_u32(items.known_trait(current.trait_id).parts().len()) {
            add(&mut all, current.part(items, inference, index, goals));
        }
    }
    all
}
