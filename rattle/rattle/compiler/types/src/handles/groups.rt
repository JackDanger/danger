// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Groups of traits whose methods mention each other's `dyn`s, or their own.

use super::{HeadRef, PartRef, TraitRef, TypeRef};
use crate::{GhostMembers, Head, Lifetime, Parameter, Part};
use base::ItemId;

/// Each of these leads to every other, by its methods' `dyn`s and its supertraits.
#[derive(Drop)]
pub struct Group<'a> {
    /// In the order of their ids.
    pub traits: Vec<TraitRef<'a>>,
    /// Of the trait that was asked about.
    pub position: usize,
}

impl<'a> Group<'a> {
    /// This is `None` if the trait doesn't lead back to itself. It is also if any on the way has an associated
    /// type or a ghost member, or gives another anything but its own parameters, since a proof can't have that `dyn`.
    pub fn of(own: TraitRef<'a>) -> Option<Self> {
        if !is_simple(own) {
            return None;
        }
        let reached = reached_from(own);
        if !has_id(&reached, own.id()) {
            return None;
        }

        let mut traits = Vec::new();
        for &other in &reached {
            if has_id(&reached_from(other), own.id()) {
                if !is_simple(other) {
                    return None;
                }
                traits.push(other);
            }
        }
        traits.sort_by_key(|it| it.id().to_bits());
        for &member in &traits {
            if !passes_its_parameters(member, &traits) {
                return None;
            }
        }

        let position = traits.iter().position(|it| it.id() == own.id())?;
        Some(Group { traits, position })
    }

    pub fn has(&self, id: ItemId) -> bool {
        has_id(&self.traits, id)
    }
}

fn is_simple(of: TraitRef<'_>) -> bool {
    // The first part is `Self`.
    for part in of.get().parts().iter().skip(1) {
        if !matches!(part, Part::Witness(_)) {
            return false;
        }
    }
    for parameter in of.item().generics().parameters() {
        if matches!(parameter, Parameter::Const(_)) {
            return false;
        }
    }
    of.ghosts() == GhostMembers::Absent
}

/// Whether it gives each of these traits exactly its own lifetimes and types, so that one list serves the group.
fn passes_its_parameters(of: TraitRef<'_>, group: &[TraitRef<'_>]) -> bool {
    for &(other, bound, has_subject) in &mentions_in(of) {
        if has_id(group, other.id()) && !has_own_arguments(of, bound, has_subject as usize) {
            return false;
        }
    }
    true
}

fn has_own_arguments(of: TraitRef<'_>, bound: TypeRef<'_>, skipped: usize) -> bool {
    let (mut lifetimes, mut types) = (0u32, 1u32);
    for lifetime in bound.lifetimes() {
        if *lifetime != Lifetime::Declared(lifetimes) {
            return false;
        }
        lifetimes = lifetimes.saturating_add(1);
    }
    for argument in bound.children().skip(skipped) {
        if argument.head() != Head::Parameter(types) {
            return false;
        }
        types = types.saturating_add(1);
    }

    // The last parameter is its witness.
    let generics = of.item().generics();
    lifetimes as usize == generics.lifetimes().len()
        && (types as usize).saturating_add(1) == generics.parameters().len()
}

fn has_id(traits: &[TraitRef<'_>], id: ItemId) -> bool {
    for other in traits {
        if other.id() == id {
            return true;
        }
    }
    false
}

/// In one step or more.
fn reached_from<'a>(first: TraitRef<'a>) -> Vec<TraitRef<'a>> {
    let (mut reached, mut pending) = (Vec::new(), mentioned_by(first));
    while let Some(next) = pending.pop() {
        if !has_id(&reached, next.id()) {
            reached.push(next);
            pending.append(&mut mentioned_by(next));
        }
    }
    reached
}

fn mentioned_by<'a>(of: TraitRef<'a>) -> Vec<TraitRef<'a>> {
    let mut traits = Vec::new();
    for &(other, _, _) in &mentions_in(of) {
        traits.push(other);
    }
    traits
}

/// Each of its supertraits and of its methods' `dyn`s' bounds, with its trait, and whether it starts with a subject.
fn mentions_in<'a>(of: TraitRef<'a>) -> Vec<(TraitRef<'a>, TypeRef<'a>, bool)> {
    let (mut traits, mut types) = (Vec::new(), Vec::new());
    for part in &of.parts() {
        if let PartRef::Witness(bound) = part
            && bound.subject.head() == Head::Parameter(0)
        {
            traits.push((bound.of, bound.ty, true));
        }
    }

    for method in &of.methods() {
        types.push(method.ty());
    }
    while let Some(ty) = types.pop() {
        if let HeadRef::Bound { of: listed, .. } = &ty.head_ref() {
            traits.push((*listed, ty, false));
        }
        for child in ty.children() {
            types.push(child);
        }
    }
    traits
}
