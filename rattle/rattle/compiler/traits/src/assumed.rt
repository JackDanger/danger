// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The bounds that an item may assume, and those that follow from them.

mod declared;
mod inner;
mod lookup;
mod projections;
mod supertraits;

ghost {
  from Rattle.traits.specs.Assumptions use
    AssumeTraits, AssumesTrait, HasAnyAssumption, HasAssumed, HasAssumption, HasFound
};
ghost { from Rattle.types.specs.Arity use HasAllChildren, HasChild };
ghost { from Rattle.types.specs.Closure.Closed use HasItsTypes, IsClosed, Knows, NameTraits };
ghost { from Rattle.types.specs.Known use AddsNothing, IsIn, IsTrait, Keeps };
ghost { from Rattle.types.specs.Ranges use AddsGoals, HasAll, HasBoth };
ghost { from Rattle.types.specs.Table use Has };
ghost { from RattleLemmas.Options use IsSome };

use crate::bounds::{
    argument_count, as_bound, first_part, fixed_values, is_fixed, open, own_parameters,
    trait_arguments, trait_in, unify_arguments,
};
use crate::matching::{Fit, fit_together};
use crate::solver::Found;
use base::{ItemId, SmallVec, checked};
pub(crate) use declared::Declared;
pub(crate) use supertraits::{add_supertraits, has_supertrait, with_each_start, with_parts};
use types::proved::Inference;
use types::{Goal, Head, Item, ItemKind, Items, Parameter, Part, Table, Ty, UnknownKind};
use walk::Preorder;

/// A bound whose witness is a parameter, or a part of one.
#[derive(Clone, Copy)]
pub(crate) struct Assumed {
    trait_id: ItemId,
    bound: Ty,
    witness: Ty,
    /// The same, with the lifetimes that a type gives to each `for<..>` on the way to it.
    in_types: Ty,
    /// How many its own `for<..>` takes.
    taken: u32,
    /// Whether its associated types depend on a `for<..>`.
    is_under_binder: bool,
    /// Its `Self`.
    subject: Ty,
    /// The same, if that is a parameter.
    parameter: Option<u32>,
}

impl Assumed {
    /// The written bounds come before their supertraits, so they are chosen first.
    pub(crate) fn in_item(
        items: &Items,
        inference: &mut Inference,
        item: &Item,
        goals: &mut Vec<Goal>,
    ) -> SmallVec<Assumed>
        requires item { IsIn items.now item.now }
        requires knows { Knows items.now inference.old.table }
        ensures keeps { Keeps items.now inference.old inference.new }
        ensures goals { AddsGoals inference.new.table goals.old goals.new }
        ensures has { HasAssumed inference.new.table result }
        ensures traits { AssumeTraits items.now result }
    {
        let parameters = item.generics().parameters();
        let (arguments, mut assumed) = (own_parameters(inference, item), SmallVec::new());
        for index in 0..parameters.len() {
            if let Parameter::Witness(declared) = &parameters[index]
                && !item.generics().is_unwritten(index)
            {
                let bound = inference.instantiate(
                    item.table(),
                    *declared,
                    arguments.as_slice(),
                    goals,
                );
                let witness = inference.leaf(Head::Parameter(checked::to_u32(index)));
                let taken = item.table().taken_at(*declared);
                add(
                    &mut assumed,
                    Assumed::taking(items, inference, bound, witness, witness, taken),
                );
            }
        }
        if assumed.is_empty() {
            return assumed;
        }

        // A trait's own witness is the first that its method has.
        if is_in_trait(items, item)
            && let Some(&own) = assumed.as_slice().first()
        {
            for index in 0..checked::to_u32(items.known_trait(own.trait_id).parts().len()) {
                if is_condition(items, own.trait_id, index) {
                    add(&mut assumed, own.part(items, inference, index, goals));
                }
            }
        }

        add_supertraits(items, inference, &mut assumed, goals);
        with_refinements_first(inference, assumed)
    }

    /// The same, with the item's other written bounds. Each of those stands in for its own witness.
    pub(crate) fn in_header(
        items: &Items,
        inference: &mut Inference,
        item: &Item,
        goals: &mut Vec<Goal>,
    ) -> SmallVec<Assumed>
        requires item { IsIn items.now item.now }
        requires knows { Knows items.now inference.old.table }
        ensures keeps { Keeps items.now inference.old inference.new }
        ensures goals { AddsGoals inference.new.table goals.old goals.new }
        ensures has { HasAssumed inference.new.table result }
        ensures traits { AssumeTraits items.now result }
    {
        let (arguments, mut others) = (own_parameters(inference, item), SmallVec::new());
        for &declared in bounds_without_witness(item).as_slice() {
            let bound = inference.instantiate(item.table(), declared, arguments.as_slice(), goals);
            add(&mut others, Assumed::new(items, inference, bound, bound));
        }
        add_supertraits(items, inference, &mut others, goals);

        let mut assumed = Assumed::in_item(items, inference, item, goals);
        assumed.extend_from_slice(others.as_slice());
        assumed
    }

    pub(crate) fn witness(&self) -> Ty
        ensures { result ≡ self.now.witness }
    {
        self.witness
    }

    pub(crate) fn trait_id(&self) -> ItemId
        ensures { result ≡ self.now.trait_id }
    {
        self.trait_id
    }

    pub(crate) fn subject(&self) -> Ty
        ensures { result ≡ self.now.subject }
    {
        self.subject
    }

    pub(crate) fn bound(&self) -> Ty
        ensures { result ≡ self.now.bound }
    {
        self.bound
    }

    /// Its witness, if its arguments can be made those of the bound.
    pub(crate) fn apply(&self, inference: &mut Inference, bound: Ty) -> Found
        requires has { Has inference.old.table bound }
        requires own { HasAssumption inference.old.table self.now }
        ensures keeps { AddsNothing inference.old.table inference.new.table }
        ensures has { HasFound inference.new.table result }
    {
        if unify_arguments(inference, self.bound, bound) {
            Found::Witness(self.witness)
        } else {
            Found::Nothing
        }
    }

    pub(crate) fn new(
        items: &Items,
        inference: &mut Inference,
        bound: Ty,
        witness: Ty,
    ) -> Option<Assumed>
        requires has { HasBoth inference.old.table bound witness }
        requires closed { IsClosed items.now }
        requires knows { Knows items.now inference.old.table }
        ensures keeps { Keeps items.now inference.old inference.new }
        ensures has { HasAnyAssumption inference.new.table result }
        ensures is_trait { AssumesTrait items.now result }
    {
        Assumed::taking(items, inference, bound, witness, witness, 0)
    }

    fn taking(
        items: &Items,
        inference: &mut Inference,
        bound: Ty,
        witness: Ty,
        in_types: Ty,
        taken: u32,
    ) -> Option<Assumed>
        requires has { HasBoth inference.old.table bound witness }
        requires in_types { Has inference.old.table in_types }
        requires closed { IsClosed items.now }
        requires knows { Knows items.now inference.old.table }
        ensures keeps { Keeps items.now inference.old inference.new }
        ensures has { HasAnyAssumption inference.new.table result }
        ensures is_trait { AssumesTrait items.now result }
    {
        let opened = open(inference, bound);
        let (trait_id, subject) = as_bound(inference, opened)?;
        let parameter = match inference.head(subject) {
            Head::Parameter(index) => Some(index),
            _ => None,
        };
        Some(Assumed {
            trait_id,
            bound: opened,
            subject,
            witness,
            in_types,
            taken,
            is_under_binder: taken > 0 || in_types != witness,
            parameter,
        })
    }

    /// The bound that one of the trait's parts is a witness of.
    fn part(
        &self,
        items: &Items,
        inference: &mut Inference,
        index: u32,
        goals: &mut Vec<Goal>,
    ) -> Option<Assumed>
        requires own { HasAssumption inference.old.table self.now }
        requires is_trait { IsTrait items.now self.now.trait_id }
        requires knows { Knows items.now inference.old.table }
        ensures keeps { Keeps items.now inference.old inference.new }
        ensures goals { AddsGoals inference.new.table goals.old goals.new }
        ensures has { HasAnyAssumption inference.new.table result }
        ensures is_trait { AssumesTrait items.now result }
    {
        let Part::Witness(declared) = items
            .known_trait(self.trait_id)
            .parts()
            .get(index as usize)?
        else {
            return None;
        };

        // The bound may fix the whole part to another witness.
        let fixed = fixed_values(inference, self.bound, index);
        if fixed
            .as_slice()
            .iter()
            .any(|value| !is_fixed(inference.head(*value)))
        {
            return None;
        }

        let of = items.known(self.trait_id);
        let arguments = trait_arguments(inference, of, self.bound, self.witness);
        let table = of.table();
        let plain = inference.instantiate(table, *declared, arguments.as_slice(), goals);

        let (head, children) = inference.node(plain);
        let mut parts = SmallVec::from_slice(children);
        parts.extend_from_slice(fixed.as_slice());
        let bound = inference.make(head, &[], parts.as_slice());
        let witness = inference.make(Head::Part(index), &[], &[self.witness]);
        let in_types = if self.is_under_binder {
            self.projection(inference, witness, index)
        } else {
            witness
        };
        let taken = table.taken_at(*declared);
        Assumed::taking(items, inference, bound, witness, in_types, taken)
    }
}

pub(crate) fn bounds_without_witness(item: &Item) -> SmallVec<Ty>
    requires { HasItsTypes item.now }
    ensures { HasAll item.now.table result }
{
    let mut bounds = SmallVec::new();
    match item.kind() {
        ItemKind::Type(it) => bounds.extend_from_slice(it.bounds()),
        ItemKind::Trait(it) => {
            for part in it.parts() {
                if let Part::Witness(bound) = part {
                    bounds.push(*bound);
                }
            }
        }
        _ => {}
    }
    bounds
}

/// The parts of a trait that are bounds on its part `subject`, with their traits. Part 0 is `Self`.
pub(crate) fn bounds_on(items: &Items, trait_id: ItemId, subject: u32) -> SmallVec<(u32, ItemId)>
    requires { IsTrait items.now trait_id }
    ensures { NameTraits items.now result }
{
    let (table, parts) = (
        items.known(trait_id).table(),
        items.known_trait(trait_id).parts(),
    );
    let wanted = if subject == 0 {
        Head::Parameter(0)
    } else {
        Head::Part(subject)
    };

    let mut found = SmallVec::new();
    for index in 0..parts.len() {
        if let Part::Witness(bound) = &parts[index]
            && let Some(other) = trait_in(table.head_at(*bound))
            && table.head_at(first_part(table, *bound)) == wanted
        {
            found.push((checked::to_u32(index), other));
        }
    }
    found
}

/// Whether a part of a trait is a bound on something other than `Self` or one of its associated
/// types. Only the trait's own methods may assume such a bound, unless it is an [`inner`] one.
pub fn is_condition(items: &Items, trait_id: ItemId, index: u32) -> bool
    requires { IsTrait items.now trait_id }
{
    let table = items.known(trait_id).table();
    let Some(Part::Witness(bound)) = items.known_trait(trait_id).parts().get(index as usize) else {
        return false;
    };
    trait_in(table.head_at(*bound)).is_some() && is_on_other_type(table, *bound).unwrap()
}

/// It is `None` if a type lacks its child.
pub(crate) fn is_on_other_type(table: &Table, bound: Ty) -> Option<bool>
    requires { Has table.now bound }
    ensures { HasChild table.now bound → HasAllChildren table.now → IsSome result }
{
    let subject = *table.children_at(bound).first()?;
    match table.head_at(subject) {
        Head::Parameter(parameter) => Some(parameter != 0),
        Head::Part(_) => {
            let owner = *table.children_at(subject).first()?;
            Some(!matches!(table.head_at(owner), Head::Parameter(_)))
        }
        _ => Some(true),
    }
}

/// Whether it is a trait's method or family, or an item for the `impl Trait` or the future that a method
/// returns.
fn is_in_trait(items: &Items, item: &Item) -> bool {
    let function = returner_of(items, item).unwrap_or(item);
    matches!(function.kind(), ItemKind::Function(it) if it.owner().enclosing_trait().is_some())
        || (matches!(item.kind(), ItemKind::Trait(_)) && items.as_family(item.id()).is_some())
}

fn returner_of<'a>(items: &'a Items, item: &'a Item) -> Option<&'a Item> {
    let whole = match item.kind() {
        ItemKind::Function(it) if let types::Owner::Impl(id) = it.owner() => items.find(id)?,
        _ => item,
    };
    let origin = match whole.kind() {
        ItemKind::Impl(it) => it.origin(),
        ItemKind::Type(it) => it.origin(),
        _ => return None,
    };
    match origin {
        types::Origin::Opaque(id) | types::Origin::Coroutine(id) => items.find(id),
        _ => None,
    }
}

fn add(list: &mut SmallVec<Assumed>, assumed: Option<Assumed>)
    ensures traits {
        (items : _)
        → AssumeTraits items list.old
        → AssumesTrait items assumed
        → AssumeTraits items list.new
    }
    ensures has {
        (table : _)
        → HasAssumed table list.old
        → HasAnyAssumption table assumed
        → HasAssumed table list.new
    }
{
    if let Some(it) = assumed {
        list.push(it);
    }
}

/// A method's `where Self: Iterator<Item = u8>` says more than the bound that it inherits.
fn with_refinements_first(inference: &Inference, assumed: SmallVec<Assumed>) -> SmallVec<Assumed>
    requires { HasAssumed inference.now.table assumed }
    ensures has { HasAssumed inference.now.table result }
    ensures traits { (items : _) → AssumeTraits items assumed → AssumeTraits items result }
{
    let (all, mut ordered) = (assumed.as_slice(), SmallVec::new());
    for &it in all {
        if is_refinement(inference, all, it) {
            ordered.push(it);
        }
    }
    if ordered.is_empty() {
        return assumed;
    }

    for &it in all {
        if !is_refinement(inference, all, it) {
            ordered.push(it);
        }
    }
    ordered
}

/// Whether it fixes a type to something other than a projection, where another fixes none.
fn is_refinement(inference: &Inference, all: &[Assumed], assumed: Assumed) -> bool
    requires all { HasAssumed inference.now.table all.now }
    requires assumed { HasAssumption inference.now.table assumed }
{
    let mut fixes_a_type = false;
    for &part in inference.children(assumed.bound) {
        if is_fixed(inference.head(part))
            && let &[value] = inference.children(part)
        {
            fixes_a_type = fixes_a_type
                || !matches!(inference.head(value), Head::Binding(_) | Head::Unknown(_));
        }
    }
    if !fixes_a_type {
        return false;
    }

    for other in all {
        if other.trait_id == assumed.trait_id
            && argument_count(inference, other.bound) == inference.children(other.bound).len()
            && arguments_fit(inference, other.bound, assumed.bound) == Fit::Yes
        {
            return true;
        }
    }
    false
}

pub(crate) fn refers_to_unknown(inference: &Inference, ty: Ty) -> bool
    requires { Has inference.now.table ty }
{
    let mut walk = Preorder::new(ty);
    while let Some(part) = walk.next() {
        for &child in inference.children(part) {
            if inference.unknown_kind(child) == Some(UnknownKind::Any)
                && matches!(inference.head(part), Head::Reference(_))
            {
                return true;
            }
        }
        walk.enter(inference.children(part));
    }
    false
}

pub(crate) fn arguments_fit(inference: &Inference, a: Ty, b: Ty) -> Fit
    requires { HasBoth inference.now.table a b }
{
    let mut worst = Fit::Yes;
    for (&left, &right) in inference.children(a).iter().zip(inference.children(b)) {
        if is_fixed(inference.head(left)) || is_fixed(inference.head(right)) {
            break;
        }
        worst = worst.max(fit_together(inference, left, right));
    }
    worst
}
