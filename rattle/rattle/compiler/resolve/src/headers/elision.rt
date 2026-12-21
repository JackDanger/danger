// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The lifetimes of an impl's method, where its trait decides them.
//!
//! In `impl Add<&V> for V`, `fn add(self, other: &V)` gets no lifetime of its own. Every call goes
//! through the trait and so picks the impl's. The method takes that one too, so that its contract is
//! exactly its trait's.
//!
//! A result that the trait hides is given a call's lifetimes by position. So such a method's
//! are put in its declaration's order. An elided one is also replaced where the declaration has
//! `'static`, one of the trait's, or one that it has used before.

ghost { from Rattle.types.specs.Table use Has };

use crate::headers::results::has_hidden_result;
use crate::scope::Preset;
use crate::terms::trait_of;
use base::{ItemId, checked};
use types::{Head, Item, ItemKind, Items, Lifetime, Table, Ty};
use walk::Preorder;

/// A type and the table that it is in.
type Term<'a> = (&'a Table, Ty);

/// What a method's lifetimes stand for, by their indices.
#[derive(Drop)]
struct Pairs {
    /// What an elided one is replaced by.
    given: Vec<(u32, Lifetime)>,
    /// If its result is hidden, a position among its declaration's own.
    declared: Vec<(u32, usize)>,
}

/// The lifetimes to resolve a method with again, if they differ from those that it writes.
pub(super) fn preset(items: &Items, owner: ItemId, method: &Item) -> Option<Preset> {
    let (header, names) = (items.find(owner)?, method.generics().lifetimes());
    let first = checked::to_u32(header.generics().lifetimes().len());
    let end = checked::to_u32(names.len());
    if first == end {
        return None;
    }

    let pairs = pair_parameters(items, header, method)?;
    if pairs.given.is_empty() && pairs.declared.is_empty() {
        return None;
    }

    let (mut kept, mut elided) = (Vec::new(), Vec::new());
    for index in first..end {
        if !matches!(names.get(index as usize), Some(name) if name.as_str() == "_") {
            kept.push(index);
        } else if let Some(given) = given_for(&pairs.given, index) {
            elided.push(given);
        } else {
            kept.push(index);
            elided.push(Lifetime::Declared(index));
        }
    }

    let ordered = in_declared_order(&kept, &pairs.declared).unwrap_or(kept);
    if ordered.iter().copied().eq(first..end) {
        return None;
    }
    Some(Preset::new(ordered, elided))
}

/// Moves each lifetime to its position in the declaration, and fills the gaps with those that no
/// parameter has. It is `None` unless they pair one to one.
fn in_declared_order(kept: &[u32], pairs: &[(u32, usize)]) -> Option<Vec<u32>> {
    let mut unpaired = kept.to_vec();
    unpaired.retain(|index| !pairs.iter().any(|pair| pair.0 == *index));
    unpaired.reverse();

    let mut ordered = Vec::new();
    for position in 0..kept.len() {
        let next = first_at(pairs, position).or_else(|| unpaired.pop())?;
        if !kept.contains(&next) || ordered.contains(&next) {
            return None;
        }
        ordered.push(next);
    }
    Some(ordered)
}

fn given_for(given: &[(u32, Lifetime)], index: u32) -> Option<Lifetime> {
    Some(given.iter().find(|pair| pair.0 == index)?.1)
}

/// The method's first lifetime that stands for this one of its declaration's.
fn first_at(pairs: &[(u32, usize)], position: usize) -> Option<u32> {
    pairs
        .iter()
        .filter(|pair| pair.1 == position)
        .map(|pair| pair.0)
        .min()
}

fn pair_parameters(items: &Items, header: &Item, method: &Item) -> Option<Pairs> {
    let (ItemKind::Impl(it), ItemKind::Function(written)) = (header.kind(), method.kind()) else {
        return None;
    };
    let bound = it.implements()?;
    let trait_id = trait_of(header.own_table().head_at(bound))?;
    let in_trait = items.find_child(trait_id, method.name())?;
    let ItemKind::Function(declared) = in_trait.kind() else {
        return None;
    };

    let (patterns, types) = (
        in_trait.own_table().children_at(declared.ty()),
        method.own_table().children_at(written.ty()),
    );
    let is_hidden = has_hidden_result(items, trait_id, method.name());
    let (mut given, mut places) = (Vec::new(), Vec::new());
    for index in 1..patterns.len().min(types.len()) {
        let pattern = (in_trait.own_table(), patterns[index]);
        let own = (method.own_table(), types[index]);
        find_arguments(pattern, own, (header.own_table(), bound), &mut given);
        if is_hidden {
            pair_lifetimes(own, pattern, &mut places);
        }
    }
    Some(with_places(given, &places, header.own_table().lifetimes_at(bound)))
}

/// `places` pairs the method's lifetimes with its declaration's. Those start with the trait's, whose
/// values in the impl are `of_trait`.
fn with_places(
    mut given: Vec<(u32, Lifetime)>,
    places: &[(u32, Lifetime)],
    of_trait: &[Lifetime],
) -> Pairs {
    let mut declared = Vec::new();
    for &(own, lifetime) in places {
        match lifetime {
            Lifetime::Declared(index) if index as usize >= of_trait.len() => {
                declared.push((own, index as usize - of_trait.len()))
            }
            Lifetime::Declared(index) => given.push((own, of_trait[index as usize])),
            _ => given.push((own, lifetime)),
        }
    }

    // Where the declaration repeats a lifetime, the method repeats its first.
    for &(later, position) in &declared {
        if let Some(earlier) = first_at(&declared, position)
            && earlier < later
        {
            let same = given_for(&given, earlier).unwrap_or(Lifetime::Declared(earlier));
            given.push((later, same));
        }
    }
    Pairs { given, declared }
}

/// Finds the parts of a written type where the trait declares `Self` or another of its parameters.
fn find_arguments(
    declared: Term<'_>,
    written: Term<'_>,
    bound: Term<'_>,
    pairs: &mut Vec<(u32, Lifetime)>,
)
    requires {
        Has declared.0.now declared.1 × Has written.0.now written.1 × Has bound.0.now bound.1
    }
{
    let mut walk = Preorder::new((declared.1, written.1));
    while let Some((pattern, part)) = walk.next() {
        if let Head::Parameter(index) = declared.0.head_at(pattern) {
            if let Some(&argument) = bound.0.children_at(bound.1).get(index as usize) {
                pair_lifetimes((written.0, part), (bound.0, argument), pairs);
            }
        } else if declared.0.head_at(pattern) == written.0.head_at(part) {
            walk.enter_pairs(declared.0.children_at(pattern), written.0.children_at(part));
        }
    }
}

fn pair_lifetimes(written: Term<'_>, given: Term<'_>, pairs: &mut Vec<(u32, Lifetime)>)
    requires { Has written.0.now written.1 × Has given.0.now given.1 }
{
    let mut walk = Preorder::new((written.1, given.1));
    while let Some((part, other)) = walk.next() {
        if written.0.head_at(part) != given.0.head_at(other) {
            continue;
        }
        for (&own, &of_impl) in written
            .0
            .lifetimes_at(part)
            .iter()
            .zip(given.0.lifetimes_at(other))
        {
            if let (Lifetime::Declared(index), Lifetime::Declared(_) | Lifetime::Static) = (
                own, of_impl,
            ) {
                pairs.push((index, of_impl));
            }
        }
        walk.enter_pairs(written.0.children_at(part), given.0.children_at(other));
    }
}
