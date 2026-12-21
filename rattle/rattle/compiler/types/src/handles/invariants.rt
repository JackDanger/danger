// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the invariants that a type keeps depend on.

use super::{BoundRef, DataRef, HeadRef, PartRef, TraitRef, TypeRef};
use crate::Head;

impl<'a> DataRef<'a> {
    /// Each other type in its fields that keeps invariants, and mentions one of this type's parameters.
    pub fn kept_in_fields(self) -> Vec<(DataRef<'a>, TypeRef<'a>)> {
        let mut found = Vec::new();
        for (_, fields) in self.variants() {
            for field in fields {
                self.add_kept(field, &mut found);
            }
        }
        found
    }

    /// What an `impl Owns` calls the invariants of each: `Heap-invariants`, then `Heap-invariants-2`.
    pub fn names_of_kept(self) -> Vec<String> {
        let (mut names, mut earlier) = (Vec::new(), Vec::new());
        for (inner, _) in self.kept_in_fields() {
            let name = inner.item().name();
            earlier.push(name);
            names.push(match count_of(&earlier, name) {
                1 => format!("{name}-invariants"),
                count => format!("{name}-invariants-{count}"),
            });
        }
        names
    }

    fn add_kept(self, field: TypeRef<'a>, found: &mut Vec<(DataRef<'a>, TypeRef<'a>)>) {
        let mut parts = field.parts();
        while let Some(ty) = parts.next() {
            if let HeadRef::Named(inner) = ty.head_ref()
                && inner.get().keeps_invariants()
                && inner.id() != self.id()
                && is_generic(ty)
            {
                found.push((inner, ty));
            }
        }
    }
}

impl<'a> TraitRef<'a> {
    /// Its supertraits, its bounds on other types, and those that their traits have in turn.
    pub fn implied_bounds(self) -> Vec<BoundRef<'a>> {
        let (mut seen, mut found, mut pending) = (Vec::new(), Vec::new(), vec![self]);
        while let Some(next) = pending.pop() {
            if seen.contains(&next.id()) {
                continue;
            }
            seen.push(next.id());

            for part in next.parts() {
                if let PartRef::Witness(bound) = part {
                    found.push(bound);
                    pending.push(bound.of);
                }
            }
        }
        found
    }
}

fn count_of(names: &[&str], wanted: &str) -> usize {
    let mut count = 0usize;
    for &name in names {
        count = count.saturating_add((name == wanted) as usize);
    }
    count
}

fn is_generic(ty: TypeRef<'_>) -> bool {
    let mut parts = ty.parts();
    while let Some(part) = parts.next() {
        if matches!(part.head(), Head::Parameter(_)) {
            return true;
        }
    }
    false
}
