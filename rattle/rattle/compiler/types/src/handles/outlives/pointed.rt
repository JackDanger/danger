// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A pointer to a closure points to a generated function, which calls it. So that function has to assume the
//! bounds that the closure does, as `calls.rt` gives them.

use super::{
    add_required_lifetimes, has_well_formed_parts, lifetimes_implied_by_types, origin_of,
    push_children, well_formed_parts, without_lone_reference,
};
use crate::{FunctionRef, KindRef, Lifetime, Origin, TypeRef};

/// In each pair, the second outlives the first. Any other function has none.
pub fn related_as_pointer(function: FunctionRef<'_>) -> Vec<(Lifetime, Lifetime)> {
    let Some(fixed) = lifetimes_of_closure(function) else {
        return Vec::new();
    };
    let is_picked =
        |it: Lifetime| matches!(it, Lifetime::Declared(index) if index as usize >= fixed);

    let mut pairs = lifetimes_implied_by_types(implying(function));
    pairs.retain(|it| is_picked(it.1));
    for ty in well_formed_parts(implying(function)) {
        if matches!(origin_of(ty), Origin::Written) {
            add_required_lifetimes(&mut pairs, ty);
        }
    }
    pairs.retain(|it| is_picked(it.0));
    pairs
}

/// The parameters, less each lone reference. A lifetime in a pointer's type or a `dyn`'s bounds doesn't count.
fn implying<'a>(function: FunctionRef<'a>) -> Vec<TypeRef<'a>> {
    let (mut pending, mut mentioned) = (Vec::new(), Vec::new());
    push_children(&mut pending, function.ty());
    while let Some(ty) = pending.pop() {
        mentioned.extend_from_slice(ty.lifetimes());
        if has_well_formed_parts(ty.head()) {
            push_children(&mut pending, ty);
        }
    }

    let mut types = Vec::new();
    for ty in function.signature().parameters() {
        types.push(without_lone_reference(ty, &mentioned));
    }
    types
}

/// How many its closure has. Those that each call picks come after them.
fn lifetimes_of_closure(function: FunctionRef<'_>) -> Option<usize> {
    let item = function.item();
    let parent = item.items().find(item.path().parent_id()?)?;
    match parent.kind() {
        KindRef::Type(it) if matches!(it.get().origin(), Origin::Closure(_)) => {
            Some(parent.generics().lifetimes().len())
        }
        _ => None,
    }
}
