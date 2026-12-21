// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The bounds that a closure's contract assumes, beyond those that a written impl's would.

use super::{
    add_lifetimes_in, add_required_lifetimes, has_well_formed_parts, implied_by, origin_of,
    push_children, required_by, well_formed_parts,
};
use crate::{FunctionRef, Head, HeadRef, Lifetime, Origin, TypeRef, Variance};

/// Adds each `'b: 'a` of an invariant type in a closure's header, as a future or a returned `impl Trait` is.
/// That includes its `Output`, since the body has to make such a type at just those lifetimes.
pub(super) fn add_invariant_lifetimes(pairs: &mut Vec<(Lifetime, Lifetime)>, header: TypeRef<'_>) {
    let mut types = Vec::new();
    for child in header.children() {
        if matches!(child.head(), Head::Binding(_)) {
            push_children(&mut types, child);
        } else {
            types.push(child);
        }
    }

    let mut invariant = Vec::new();
    for ty in well_formed_parts(types) {
        if matches!(origin_of(ty), Origin::Coroutine(_) | Origin::Opaque(_)) {
            add_required_lifetimes(pairs, ty);
        }
        push_invariant_arguments(&mut invariant, ty);
    }

    while let Some(ty) = invariant.pop() {
        if matches!(origin_of(ty), Origin::Written) && has_well_formed_parts(ty.head()) {
            add_required_lifetimes(pairs, ty);
            for (longer, shorter) in required_by(ty) {
                add_lifetimes_in(pairs, shorter, longer);
            }
            push_children(&mut invariant, ty);
        }
    }
}

fn push_invariant_arguments<'a>(types: &mut Vec<TypeRef<'a>>, ty: TypeRef<'a>) {
    let mut position = ty.lifetimes().len();
    for child in ty.children() {
        if is_invariant_at(ty, position) {
            types.push(child);
        }
        position = position.saturating_add(1);
    }
}

fn is_invariant_at(ty: TypeRef<'_>, position: usize) -> bool {
    match ty.head_ref() {
        HeadRef::Named(data) if matches!(data.get().origin(), Origin::Written) => {
            matches!(data.get().variances().get(position), Some(Variance::Invariant))
        }
        HeadRef::Plain(Head::Pointer { is_mutable }) => is_mutable,
        _ => false,
    }
}

/// A closure's result usually gets its borrows from an argument or a capture, whose bounds are then enough. So
/// it implies a bound only for a type with a parameter that none of those has for as long.
pub(super) fn add_implied_by_result<'a>(
    implied: &mut Vec<(TypeRef<'a>, Lifetime)>,
    method: FunctionRef<'a>,
) {
    for (ty, lifetime) in implied_by(vec![method.signature().output]) {
        let (longer, mut known) = (method.item().lifetimes_outliving(lifetime), Vec::new());
        for it in implied.as_slice() {
            if longer.contains(&it.1) {
                known.append(&mut parameters_in(it.0));
            }
        }

        let mut is_new = false;
        for index in parameters_in(ty) {
            is_new |= !known.contains(&index);
        }
        if is_new {
            implied.push((ty, lifetime));
        }
    }
}

fn parameters_in(ty: TypeRef<'_>) -> Vec<u32> {
    let (mut walk, mut all) = (ty.parts(), Vec::new());
    while let Some(part) = walk.next() {
        if let Head::Parameter(index) = part.head() {
            all.push(index);
        }
    }
    all
}
