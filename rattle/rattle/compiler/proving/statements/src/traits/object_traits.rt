// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which traits a `dyn` can be stated for.

use crate::scope::{Scope, Slot, Sort};
use crate::{Error, Summaries, if_stated};
use base::{ItemId, checked};
use types::{
    Awaited, BoundRef, GhostMembers, Group, Head, HeadRef, ItemRef, PartRef, TraitRef, TypeRef,
};
use walk::Preorder;

/// What fills one of a trait's slots, for a `dyn`.
#[derive(Clone, Copy)]
pub(crate) enum Role<'s, 'a> {
    /// `Self`.
    Hidden,
    /// One of the trait's other arguments.
    Argument,
    /// The associated type with this index, as the `dyn` gives it.
    Fixed(u32),
    /// A supertrait's associated type, likewise.
    Inherited,
    /// One that a bound on another type leaves open. No method reads it, so `Self` stands in for it.
    Unread,
    /// The future that a method returns. A `dyn Future` stands for it. This has the path of its trait's witness.
    Future(&'s [u32], Awaited<'a>),
    /// This and the next two are of a witness that the `dyn` hides.
    Witness,
    HiddenLifetime,
    /// The default members of a supertrait, or of a bound on an associated type.
    Defaults,
    /// The trait's own.
    Members,
}

/// Nothing fills an associated type that takes types, or one that a bound on anything but `Self` leaves open and
/// a method may read.
pub(crate) fn role_of<'s, 'a>(declared: TraitRef<'a>, slot: &'s Slot) -> Option<Role<'s, 'a>> {
    Some(match (slot.sort, slot.path.as_slice()) {
        (Sort::Lifetime | Sort::TypeGhosts, _) => Role::Argument,
        (Sort::Type, [first]) if *first == 0 => Role::Hidden,
        (Sort::Type | Sort::Const, [_]) => Role::Argument,
        (Sort::Type, [_, index]) => Role::Fixed(*index),
        (Sort::Type | Sort::ByLifetimes, [_, route @ .., _])
            if let Some(it) = awaited_along(declared, route)
                && let [owner @ .., _, _] = slot.path.as_slice() => Role::Future(owner, it),
        (Sort::Type, [_, route @ ..]) if is_inherited(declared, route) => Role::Inherited,
        (Sort::Type, _) if !declared.methods_read_a_bound() => Role::Unread,
        (Sort::ByLifetimes, [_, index, _])
            if declared.family(*index).is_some_and(|it| it.has_type()) => Role::Fixed(*index),
        (Sort::Witness, _) => Role::Witness,
        (Sort::HiddenLifetime, _) => Role::HiddenLifetime,
        (Sort::Members, [_]) => Role::Members,
        (Sort::Members, _) => Role::Defaults,
        _ => return None,
    })
}

/// The future whose family these parts lead to, through supertraits.
fn awaited_along<'a>(mut of: TraitRef<'a>, route: &[u32]) -> Option<Awaited<'a>> {
    for &index in route {
        match of.parts().get(index as usize).copied() {
            Some(PartRef::Witness(bound)) if bound.subject.head() == Head::Parameter(0) => {
                of = bound.of
            }
            _ => return of.awaited_at(index),
        }
    }
    None
}

/// Whether these parts lead through supertraits to an associated type.
fn is_inherited(mut of: TraitRef<'_>, route: &[u32]) -> bool {
    for &index in route {
        match of.parts().get(index as usize).copied() {
            Some(PartRef::Witness(bound)) if bound.subject.head() == Head::Parameter(0) => {
                of = bound.of
            }
            Some(PartRef::Type(_)) => return true,
            _ => return false,
        }
    }
    false
}

/// Something has to fill each slot. A `dyn`'s name holds its methods' signatures, so only a group's can
/// lead back to it.
pub(crate) fn may_be_dyn(declared: TraitRef<'_>) -> Result<bool, Error> {
    let Some(mut scope) = if_stated(Scope::new(declared.item()))? else {
        return Ok(false);
    };
    if takes_types(declared)
        || scope
            .slots()
            .iter()
            .any(|slot| role_of(declared, slot).is_none())
    {
        return Ok(false);
    }

    let own = scope.own();
    for slot in scope.slots_of(Sort::Members) {
        if !matches!(role_of(declared, &slot), Some(Role::Defaults)) {
            continue;
        }
        let Some(witness) = if_stated(scope.follow(&slot.path, &own))? else {
            return Ok(false);
        };
        let found = scope.stated_trait(&witness)?;
        if found.is_none_or(|of| of.ghosts() == GhostMembers::SomeLackDefaults) {
            return Ok(false);
        }
    }
    Ok(!mentions_itself(declared) || Group::of(declared).is_some() && declared.awaited().is_empty())
}

/// Whether one of its associated types does.
pub(crate) fn takes_types(declared: TraitRef<'_>) -> bool {
    for index in 0..checked::to_u32(declared.get().parts().len()) {
        if declared.family(index).is_some_and(|it| it.type_count() > 0) {
            return true;
        }
    }
    false
}

/// Whether a header has a `dyn` whose trait's clauses could name the members of a bound on a
/// parameter or an associated type. They would see the defaults, and not the members of the type that the `dyn` gives.
pub(crate) fn hides_family_members(
    summaries: &Summaries,
    item: ItemRef<'_>,
) -> Result<bool, Error> {
    for ty in item.types() {
        if ty.head() != Head::Dyn {
            continue;
        }
        for bound in ty.children() {
            if let HeadRef::Bound { of, .. } = &bound.head_ref()
                && has_bounded_type(*of)
                && (has_clauses(summaries, *of)? || has_starred_clauses(summaries, *of))
            {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

/// Whether it or a supertrait bounds a type other than `Self`.
fn has_bounded_type(of: TraitRef<'_>) -> bool {
    let (mut walk, mut seen) = (Preorder::new(of), Vec::new());
    while let Some(declared) = walk.next() {
        if seen.contains(&declared.id()) {
            continue;
        }
        seen.push(declared.id());

        for index in 0..checked::to_u32(declared.get().parts().len()) {
            if declared
                .family(index)
                .is_some_and(|it| !bounds_of(it.as_trait()).is_empty())
            {
                return true;
            }
        }
        for bound in bounds_of(declared) {
            if bound.subject.head() != Head::Parameter(0) {
                return true;
            }
            walk.push(bound.of);
        }
    }
    false
}

/// The bounds among its parts. It leaves out markers, which have no members.
fn bounds_of<'a>(declared: TraitRef<'a>) -> Vec<BoundRef<'a>> {
    let mut bounds = Vec::new();
    for part in &declared.parts() {
        if let PartRef::Witness(bound) = part
            && !bound.of.get().is_marker()
        {
            bounds.push(*bound);
        }
    }
    bounds
}

pub(crate) fn has_clauses(summaries: &Summaries, declared: TraitRef<'_>) -> Result<bool, Error> {
    for &method in declared.get().methods() {
        let summary = summaries.required(method)?;
        if summary.has_requires || summary.has_ensures {
            return Ok(true);
        }
    }
    Ok(false)
}

fn has_starred_clauses(summaries: &Summaries, declared: TraitRef<'_>) -> bool {
    let mut methods = declared.get().methods().iter();
    methods.any(|id| matches!(summaries.find(*id), Some(it) if it.has_starred))
}

pub(crate) fn mentions_itself(declared: TraitRef<'_>) -> bool {
    let (mut seen, mut pending) = (Vec::new(), vec![declared]);
    while let Some(next) = pending.pop() {
        for method in next.methods() {
            add_listed(method.ty(), &mut seen, &mut pending);
        }
    }
    seen.contains(&declared.id())
}

/// Adds each trait that a `dyn` in this type lists to both, unless it was seen.
fn add_listed<'a>(ty: TypeRef<'a>, seen: &mut Vec<ItemId>, pending: &mut Vec<TraitRef<'a>>) {
    let mut walk = ty.parts();
    while let Some(part) = walk.next() {
        if let HeadRef::Bound { of, .. } = &part.head_ref()
            && !seen.contains(&of.id())
        {
            seen.push(of.id());
            pending.push(*of);
        }
    }
}
