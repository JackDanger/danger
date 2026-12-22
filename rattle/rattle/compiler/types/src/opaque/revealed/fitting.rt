// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Gives a witness the lifetimes of the types that it is for, since the trait solver leaves them out.
//!
//! A real type like `Once<I::Item>` takes its lifetimes from there, and proofs read them. One that only an
//! associated type among a bound's arguments decides, as in `F: Fn(I::Item)`, stays as it is.

use super::instances::Arguments;
use super::part_of_impl;
use crate::{Head, Interner, Item, ItemKind, Items, Lifetime, Parameter, Part, Table, Ty};
use base::SmallVec;
use std::collections::HashSet;

/// An item's arguments, of which those before `next` are fitted.
#[derive(Drop)]
struct Open<'a> {
    item: &'a Item,
    at: Arguments,
    next: usize,
}

/// Whether a type has an associated type in it.
pub(super) fn takes_a_part(table: &Table, whole: Ty) -> bool {
    let (mut pending, mut seen) = (vec![whole], HashSet::new());
    while let Some(ty) = pending.pop() {
        if table.has(ty) && seen.insert(ty.index()) {
            if matches!(table.head_at(ty), Head::Part(_)) {
                return true;
            }
            pending.extend_from_slice(table.children_at(ty));
        }
    }
    false
}

/// A quicker test for a small table, since what a type has in it comes before it there.
pub(super) fn may_take_a_part(table: &Table, last: Ty) -> bool {
    for index in 0..table.len().min(last.index().saturating_add(1)) {
        if matches!(table.head_at(Ty::from_index(index)), Head::Part(_)) {
            return true;
        }
    }
    false
}

/// The same arguments of an item, which are in `to`. It gives none if they have too many witnesses.
pub(super) fn fitted<'a>(
    items: &'a Items,
    to: &mut Interner,
    item: &'a Item,
    at: Arguments,
) -> Option<Arguments> {
    let mut open = vec![Open { item, at, next: 0 }];
    for _ in 0..limits::MAX_FITTED_ARGUMENTS {
        let mut last = open.pop()?;
        if last.next < last.at.terms.len() {
            let inner = last.next_witness(items, to);
            if inner.is_none() {
                last.next = last.next.saturating_add(1);
            }
            open.push(last);
            open.extend(inner);
        } else if let Some(mut outer) = open.pop() {
            let witness = last.at.make(to)?;
            *outer.at.terms.get_mut(outer.next)? = witness;
            outer.capture_bindings(items, to, witness);
            outer.next = outer.next.saturating_add(1);
            open.push(outer);
        } else {
            let Open { at, .. } = last;
            return Some(at);
        }
    }
    None
}

impl<'a> Open<'a> {
    /// The next argument, if it is an impl's witness.
    fn next_witness(&self, items: &'a Items, to: &mut Interner) -> Option<Open<'a>> {
        let Parameter::Witness(bound) = self.item.generics().parameters().get(self.next)? else {
            return None;
        };
        self.at_bound(items, to, *self.at.terms.get(self.next)?, *bound)
    }

    /// Sets what the next bound's bindings decide, as `I: Iterator<Item = T>` does `T`.
    fn capture_bindings(&mut self, items: &Items, to: &mut Interner, witness: Ty) -> Option<()> {
        let (table, parameters) = (self.item.table(), self.item.generics().parameters());
        let Parameter::Witness(bound) = parameters.get(self.next)? else {
            return None;
        };

        for &argument in &Arguments::as_is(table, *bound)?.terms {
            let Some((index, first)) = as_binding(table, argument) else {
                continue;
            };
            let (mut pattern, mut actual) = (first, given_part(items, to, witness, index)?);

            // The borrow checker has chosen a hidden item's arguments, so this doesn't look further for those.
            if !self.item.is_hidden() {
                while let Some((of_supertrait, inner)) = as_binding(table, pattern) {
                    pattern = inner;
                    actual = given_part(items, to, actual, of_supertrait)?;
                }
                actual = value_of(items, to, actual)?;
            }
            if !takes_a_part(to.table(), actual) {
                capture(table, pattern, to.table(), actual, &mut self.at)?;
            }
        }
        Some(())
    }

    /// An impl's witness, at the types of one of this item's bounds.
    fn at_bound(
        &self,
        items: &'a Items,
        to: &mut Interner,
        witness: Ty,
        bound: Ty,
    ) -> Option<Open<'a>> {
        let own = self.item.table();
        if !own.has(bound) || !to.table().has(witness) {
            return None;
        }
        let (
            Head::Bound {
                trait_id,
                binds: 0,
                ..
            },
            Head::Impl(id),
        ) = (own.head_at(bound), to.table().head_at(witness))
        else {
            return None;
        };
        if items.implemented_by(id) != Some(trait_id) {
            return None;
        }

        let (mut at, item) = (Arguments::as_is(to.table(), witness)?, items.find(id)?);
        let header = header_of(item)?;
        let (given, count) = (at.lifetimes.len(), item.generics().lifetimes().len());
        at.lifetimes.resize(given.max(count), Lifetime::Inferred);
        for (&pattern, &ty) in header.terms.iter().zip(own.children_at(bound).iter()) {
            let actual = self
                .at
                .instantiate(to, self.item.table(), ty, Lifetime::Inferred)?;
            capture(item.table(), pattern, to.table(), actual, &mut at)?;
        }

        if at.lifetimes.iter().all(|it| *it == Lifetime::Inferred) {
            at.lifetimes.truncate(given);
        }
        Some(Open { item, at, next: 0 })
    }
}

/// The witness that an impl gives for one of its trait's parts, at the impl's own types. `whole` is the
/// impl's witness, and has these arguments.
pub(super) fn fitted_part(
    items: &Items,
    to: &mut Interner,
    whole: (Ty, &Arguments),
    index: u32,
    witness: Ty,
) -> Option<Ty> {
    let Open { item, at, .. } = open_part(items, to, whole, index, witness)?;
    fitted(items, to, item, at)?.make(to)
}

/// The same, with only what its header decides.
fn open_part<'a>(
    items: &'a Items,
    to: &mut Interner,
    (whole, given): (Ty, &Arguments),
    index: u32,
    witness: Ty,
) -> Option<Open<'a>> {
    let Head::Impl(id) = given.head else {
        return None;
    };
    let (owner, item) = (items.find(id)?, items.find(items.implemented_by(id)?)?);
    let ItemKind::Trait(declared) = item.kind() else {
        return None;
    };
    let Part::Witness(bound) = declared.parts().get(index as usize)? else {
        return None;
    };

    let mut at = header_of(owner)?;
    for ty in std::mem::replace(&mut at.terms, Vec::new()) {
        at.terms.push(given.instantiate(to, owner.table(), ty, Lifetime::Inferred)?);
    }
    at.lifetimes.clear();
    at.terms
        .truncate(item.generics().parameters().len().checked_sub(1)?);
    at.terms.push(whole);

    let of_trait = Open { item, at, next: 0 };
    of_trait.at_bound(items, to, witness, *bound)
}

/// The type or the witness that an impl's witness has for a part.
fn given_part(items: &Items, to: &mut Interner, witness: Ty, index: u32) -> Option<Ty> {
    let given = Arguments::as_is(to.table(), witness)?;
    let Head::Impl(id) = given.head else {
        return None;
    };
    let item = items.find(id)?;
    let part = given.instantiate(
        to,
        item.table(),
        part_of_impl(item, index)?,
        Lifetime::Inferred,
    )?;
    match open_part(items, to, (witness, &given), index, part) {
        Some(open) => open.at.make(to),
        None => Some(part),
    }
}

/// Replaces an associated type, for as long as an impl gives it.
fn value_of(items: &Items, to: &mut Interner, mut ty: Ty) -> Option<Ty> {
    for _ in 0..limits::MAX_NORMALIZING_PASSES {
        let entry = Arguments::as_is(to.table(), ty)?;
        let (Head::Part(index), true) = (entry.head, entry.lifetimes.is_empty()) else {
            break;
        };
        let Some(value) = given_part(items, to, *entry.terms.first()?, index) else {
            break;
        };
        ty = value;
    }
    Some(ty)
}

/// The index of its part, and its value.
fn as_binding(table: &Table, ty: Ty) -> Option<(u32, Ty)> {
    if !table.has(ty) {
        return None;
    }
    let Head::Binding(index) = table.head_at(ty) else {
        return None;
    };
    Some((index, *table.children_at(ty).first()?))
}

/// The struct or the enum with this head, if its fields may use a part of a witness.
pub(super) fn taker_of_parts(items: &Items, head: Head) -> Option<&Item> {
    let Head::Named(id) = head else {
        return None;
    };
    let item = items.find(id)?;
    if item.may_take_parts() {
        Some(item)
    } else {
        None
    }
}

/// Fits the witnesses among such a type's arguments, and leaves the others.
pub(super) fn fit_witnesses(items: &Items, to: &mut Interner, entry: &mut Arguments) -> Option<()> {
    let item = taker_of_parts(items, entry.head)?;
    let at = fitted(items, to, item, entry.clone())?;
    for (index, parameter) in item.generics().parameters().iter().enumerate() {
        if let Parameter::Witness(_) = parameter {
            *entry.terms.get_mut(index)? = *at.terms.get(index)?;
        }
    }
    Some(())
}

fn header_of(item: &Item) -> Option<Arguments> {
    match item.kind() {
        ItemKind::Impl(it) => Arguments::as_is(item.table(), it.implements()?),
        _ => None,
    }
}

/// Gives lifetimes to those of an impl's arguments that a type in its header decides.
fn capture(header: &Table, pattern: Ty, table: &Table, ty: Ty, at: &mut Arguments) -> Option<()> {
    let mut pending = SmallVec::from_slice(&[(pattern, ty)]);
    while let Some((pattern, ty)) = pending.pop() {
        if !header.has(pattern) || !table.has(ty) {
            return None;
        }
        match (header.head_at(pattern), table.head_at(ty)) {
            (Head::Part(_), _) | (_, Head::Impl(_) | Head::Binding(_)) => {}
            (Head::Parameter(index), _) => {
                let argument = at.terms.get_mut(index as usize)?;
                if are_alike(table, *argument, ty) {
                    *argument = ty;
                }
            }
            (head, other) if head == other && !head.binds_lifetimes() => {
                let (written, actual) = (header.lifetimes_at(pattern), table.lifetimes_at(ty));
                capture_lifetimes(written, actual, &mut at.lifetimes);
                let terms = header.children_at(pattern);
                for (&inner, &given) in terms.iter().zip(table.children_at(ty).iter()) {
                    pending.push((inner, given));
                }
            }
            _ => {}
        }
    }
    Some(())
}

/// Whether they are one type to MIR, which has no lifetimes or levels.
fn are_alike(table: &Table, left: Ty, right: Ty) -> bool {
    let (mut pending, mut seen) = (SmallVec::from_slice(&[(left, right)]), HashSet::new());
    while let Some((left, right)) = pending.pop() {
        if left == right || !seen.insert((left.index(), right.index())) {
            continue;
        }
        if !table.has(left) || !table.has(right) || table.head_at(left) != table.head_at(right) {
            return false;
        }
        let (lefts, rights) = (table.children_at(left), table.children_at(right));
        if lefts.len() != rights.len() {
            return false;
        }
        for (&inner, &other) in lefts.iter().zip(rights.iter()) {
            pending.push((inner, other));
        }
    }
    true
}

fn capture_lifetimes(written: &[Lifetime], actual: &[Lifetime], found: &mut Vec<Lifetime>) {
    for (&pattern, &lifetime) in written.iter().zip(actual.iter()) {
        if let Lifetime::Declared(index) = pattern
            && let Some(it) = found.get_mut(index as usize)
        {
            *it = lifetime;
        }
    }
}
