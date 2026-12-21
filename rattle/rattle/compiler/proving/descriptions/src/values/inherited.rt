// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The types that a bound fixes in its supertraits. A *route* is the index of each part on the way to one.

use super::Value;
use types::{Head, PartRef, TraitRef, TypeRef};

/// Each type that a bound fixes, after its route. For a generic associated type, it is the whole binding.
pub fn bindings<'a>(bound: TypeRef<'a>) -> Vec<(Vec<usize>, TypeRef<'a>)> {
    let mut all = Vec::new();
    for child in bound.children() {
        let (mut route, mut value) = (Vec::new(), child);
        while let (Head::Binding(index), Some(inner)) = (value.head(), value.children().next()) {
            route.push(index as usize);
            if value.is_generic_binding() {
                break;
            }
            value = inner;
        }
        if !route.is_empty() {
            all.push((route, value));
        }
    }
    all
}

/// Those whose route starts with this part, each with the rest of its route.
pub fn fixed_within<'a>(
    fixed: &[(Vec<usize>, Value<'a>)],
    index: usize,
) -> Vec<(Vec<usize>, Value<'a>)> {
    let mut within = Vec::new();
    for (route, value) in fixed {
        if let [first, rest @ ..] = route.as_slice()
            && *first == index
        {
            within.push((rest.to_vec(), value.clone()));
        }
    }
    within
}

pub fn fixed_at<'a>(bound: TypeRef<'a>, wanted: &[usize]) -> Option<TypeRef<'a>> {
    for (route, ty) in &bindings(bound) {
        if route.as_slice() == wanted {
            return Some(*ty);
        }
    }
    None
}

/// The routes to the associated types that a trait leaves open in its supertraits.
pub fn open_routes(of: TraitRef<'_>) -> Vec<Vec<usize>> {
    let (mut open, mut fixed) = (Vec::new(), Vec::new());
    let mut pending = vec![(Vec::new(), of)];
    while let Some((outer, declared)) = pending.pop() {
        let parts = declared.parts();
        for index in 1..parts.len() {
            let route = joined(outer.as_slice(), &[index]);
            if fixed.contains(&route) {
                continue;
            }

            match parts.get(index).copied() {
                Some(PartRef::Type(_)) if !outer.is_empty() => open.push(route),
                Some(PartRef::Witness(bound)) if bound.subject.head() == Head::Parameter(0) => {
                    for (inner, _) in &bindings(bound.ty) {
                        fixed.push(joined(&route, inner));
                    }
                    pending.push((route, bound.of));
                }
                _ => {}
            }
        }
    }
    open
}

fn joined(first: &[usize], second: &[usize]) -> Vec<usize> {
    let mut route = first.to_vec();
    route.extend_from_slice(second);
    route
}
