// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

ghost { from Rattle.resolve.specs.Arities use HasArities, HasSlot, IsFlawless, slot_count };
ghost { from Rattle.resolve.specs.Rounds use IsOf };
ghost { from Rattle.resolve.specs.Terms use HasData, HasFirsts };
ghost { from Rattle.types.specs.Closure.Closed use HasTraits, Knows, KnowsHead };
ghost { from Rattle.types.specs.Table use Has };
ghost { from Rattle.types.types use head-Head as Head };

use super::arity::{data_item, definition_in, open, parameter_at};
use super::fields_of;
use super::unused::is_in_no_field;
use crate::inferred::{Known, slot_count};
use base::ItemId;
use types::{Access, Head, Item, Items, LangItem, Lifetime, Parameter, Ty, Variance};
use walk::Preorder;

/// `None` for a parameter that no field has used yet.
pub(crate) type Variances = Vec<Option<Variance>>;

pub(super) fn variances_of(items: &Items, known: &Known<'_>, item: &Item) -> Variances
    requires known { IsOf items.now known.now }
    requires item { IsFlawless items.now item.now }
    requires traits { HasTraits items.now }
    ensures { length result ≡ slot_count item.now }
{
    let built_in = match item.lang() {
        Some(
            LangItem::PhantomData | LangItem::NonNull | LangItem::MaybeUninit | LangItem::MaybeNan,
        ) => Some(Variance::Covariant),
        Some(LangItem::UnsafeCell | LangItem::Table | LangItem::Simd) => Some(Variance::Invariant),
        Some(
            LangItem::RefSlice
            | LangItem::RefDyn
            | LangItem::PinDyn
            | LangItem::BoxDyn
            | LangItem::PinBoxDyn,
        ) => {
            return vec![Some(Variance::Covariant); slot_count(item)];
        }
        Some(LangItem::MutSlice | LangItem::MutDyn) => {
            return before_fields(item, Some(Variance::Covariant), Some(Variance::Invariant));
        }
        _ => None,
    };

    let mut found = before_fields(item, built_in, built_in);
    add_fields(items, known, item, &mut found);
    found
}

pub(super) fn settled(variances: &[Option<Variance>]) -> Vec<Variance> {
    let mut all = Vec::with_capacity(variances.len());
    for variance in variances {
        all.push(variance.unwrap_or(Variance::Invariant));
    }
    all
}

fn before_fields(
    item: &Item,
    of_lifetimes: Option<Variance>,
    of_types: Option<Variance>,
) -> Variances
    ensures { length result ≡ slot_count item.now }
{
    let parameters = item.generics().parameters();
    let mut found = vec![of_lifetimes; item.generics().lifetimes().len()];
    for index in 0..parameters.len() {
        found.push(match &parameters[index] {
            Parameter::Type(_) => of_types,
            Parameter::Const(_) => Some(Variance::Invariant),
            Parameter::Witness(_) => Some(Variance::Covariant),
        });
    }
    found
}

fn add_fields(items: &Items, known: &Known<'_>, item: &Item, found: &mut Variances)
    requires known { IsOf items.now known.now }
    requires item { IsFlawless items.now item.now }
    requires traits { HasTraits items.now }
    requires slots { length found.old ≡ slot_count item.now }
    ensures { length found.new ≡ length found.old }
{
    if found.is_empty() {
        return;
    }

    let mut uses = Preorder::empty();
    uses.enter_with(&fields_of(item), Variance::Covariant);
    while let Some((ty, variance)) = uses.next() {
        visit_parameter(items, item, ty, variance, &mut uses, found);
        visit_lifetimes(items, known, item, ty, variance, found);
        enter(items, known, item, ty, variance, &mut uses);
    }
}

fn visit_parameter(
    items: &Items,
    item: &Item,
    ty: Ty,
    variance: Variance,
    uses: &mut Preorder<(Ty, Variance)>,
    found: &mut Variances,
)
    requires item { HasArities items.now item.now }
    requires traits { HasTraits items.now × Knows items.now item.now.table }
    requires has { Has item.now.table ty }
    requires uses { HasFirsts item.now.table uses.old }
    requires slots { length found.old ≡ slot_count item.now }
    ensures uses { HasFirsts item.now.table uses.new }
    ensures slots { length found.new ≡ length found.old }
{
    let Some((slot, bound)) = parameter_at(items, item, ty) else {
        return;
    };
    record(found, slot, variance);

    // A witness is invariant wherever a type is taken from it.
    if let Some(bound) = bound
        && matches!(variance, Variance::Invariant)
        && has_types(items, item.table().head_at(bound))
    {
        uses.push((bound, Variance::Invariant));
    }
}

fn has_types(items: &Items, bound: Head) -> bool
    requires { HasTraits items.now × KnowsHead items.now bound }
{
    matches!(bound, Head::Bound { trait_id, .. } if traits::has_types(items, trait_id))
}

fn visit_lifetimes(
    items: &Items,
    known: &Known<'_>,
    item: &Item,
    ty: Ty,
    outer: Variance,
    found: &mut Variances,
)
    requires known { IsOf items.now known.now }
    requires item { IsFlawless items.now item.now }
    requires has { Has item.now.table ty }
    requires slots { length found.old ≡ slot_count item.now }
    ensures { length found.new ≡ length found.old }
{
    let (head, lifetimes, _parts) = open(item, ty);
    let variance = beside(lifetimes, outer);
    for slot in 0..lifetimes.len() {
        if let Lifetime::Declared(index) = lifetimes[slot]
            && let Some(inner) = variance_in(items, known, head, slot).or(if_fixed(variance))
        {
            record(found, index as usize, compose(variance, inner));
        }
    }
}

/// Adds the types in `ty` to `uses`.
fn enter(
    items: &Items,
    known: &Known<'_>,
    item: &Item,
    ty: Ty,
    outer: Variance,
    uses: &mut Preorder<(Ty, Variance)>,
)
    requires known { IsOf items.now known.now }
    requires item { IsFlawless items.now item.now }
    requires has { Has item.now.table ty }
    requires uses { HasFirsts item.now.table uses.old }
    ensures { HasFirsts item.now.table uses.new }
{
    let (head, lifetimes, parts) = open(item, ty);
    let variance = beside(lifetimes, outer);
    for index in 0..parts.len() {
        let slot = lifetimes.len() + index;
        if let Some(inner) = variance_in(items, known, head, slot).or(if_fixed(variance)) {
            let part = parts[index];
            let is_witness = is_whole_witness(item, item.table().head_at(part));

            // A witness counts only if a field uses one of its parts, and is then invariant.
            if !is_witness || matches!(inner, Variance::Invariant) {
                uses.push((part, compose(variance, inner)));
            }
        }
    }
}

/// Inside an invariant type, even an argument that its own type doesn't use is invariant.
fn if_fixed(outer: Variance) -> Option<Variance> {
    match outer {
        Variance::Invariant => Some(outer),
        _ => None,
    }
}

fn is_whole_witness(item: &Item, head: Head) -> bool {
    let Head::Parameter(index) = head else {
        return matches!(head, Head::Impl(_) | Head::BuiltIn(_));
    };
    matches!(
        item.generics().parameters().get(index as usize),
        Some(Parameter::Witness(_))
    )
}

/// In `fn(&A) -> &B`, another `A` or `B` would change what the bound lifetime may assume.
fn beside(lifetimes: &[Lifetime], variance: Variance) -> Variance {
    if lifetimes
        .iter()
        .any(|it| matches!(it, Lifetime::HigherRanked { .. }))
    {
        Variance::Invariant
    } else {
        variance
    }
}

fn variance_in(items: &Items, known: &Known<'_>, head: Head, slot: usize) -> Option<Variance>
    requires known { IsOf items.now known.now }
    requires head { KnowsHead items.now head }
    requires slot { (id : ℕ) → head ≡ Head.Named id → HasSlot items.now id slot }
{
    Some(match head {
        Head::Named(id) => return variance_so_far(items, known, id, slot),
        Head::Reference(Access::Shared | Access::Owning) | Head::Pointer { is_mutable: false } =>
            Variance::Covariant,
        Head::Array | Head::MaybeUninit | Head::Tuple => Variance::Covariant,
        Head::Reference(_) | Head::Dyn | Head::Function { .. } if slot == 0 => Variance::Covariant,
        Head::Function { .. } => Variance::Contravariant,
        _ => Variance::Invariant,
    })
}

fn variance_so_far(items: &Items, known: &Known<'_>, id: ItemId, slot: usize) -> Option<Variance>
    requires known { IsOf items.now known.now }
    requires is_type { HasData items.now id }
    requires slot { HasSlot items.now id slot }
{
    let named = data_item(items, id);
    match known.get(id) {
        Some(facts) => match facts.variances[slot] {
            None if is_in_no_field(named, slot) => Some(Variance::Invariant),
            so_far => so_far,
        },
        None => Some(definition_in(named).variances()[slot]),
    }
}

fn record(found: &mut Variances, slot: usize, variance: Variance)
    requires { slot < length found.old }
    ensures { length found.new ≡ length found.old }
{
    let agrees = found[slot].unwrap_or(variance) == variance;
    let both = if agrees {
        variance
    } else {
        Variance::Invariant
    };
    found[slot] = Some(both);
}

fn compose(outer: Variance, inner: Variance) -> Variance {
    match (outer, inner) {
        (Variance::Invariant, _) | (_, Variance::Invariant) => Variance::Invariant,
        _ if outer == inner => Variance::Covariant,
        _ => Variance::Contravariant,
    }
}
