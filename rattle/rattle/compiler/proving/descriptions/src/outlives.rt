// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The lifetimes in a method's result, a bound and a type.

use crate::values::{Arguments, Node, Region, Value, Values};
use types::{FunctionRef, Lifetime, Outlives, TraitRef};
use walk::Preorder;

/// Whether it is an `unsafe trait` with ghost members, on which what a type owns may depend.
pub fn is_relied_on(of: TraitRef<'_>) -> bool {
    of.get().is_unsafe()
        && !of.get().is_marker()
        && of.get().ghosts() != types::GhostMembers::Absent
}

/// Whether the trait itself has this bound between its lifetimes.
pub fn are_of(of: TraitRef<'_>, shorter: Lifetime, longer: Lifetime) -> bool {
    let bound = Outlives::Lifetime { longer, shorter };
    of.item().generics().outlives().contains(&bound)
}

/// Whether an impl's method returns `'static`, or one of the impl's lifetimes, where its trait has one of
/// the call's. Each comes with the number of lifetimes that it inherits.
pub fn has_longer_result(
    (written, of_impl): (FunctionRef<'_>, usize),
    (declared, of_trait): (FunctionRef<'_>, usize),
) -> bool {
    let count = |it: FunctionRef<'_>| it.item().generics().lifetimes().len();
    if count(written).saturating_sub(of_impl) != count(declared).saturating_sub(of_trait) {
        return false;
    }

    let mut walk = Preorder::new((written.signature().output, declared.signature().output));
    while let Some((ty, other)) = walk.next() {
        if ty.head() != other.head() {
            continue;
        }
        for (own, wanted) in ty.lifetimes().iter().zip(other.lifetimes().iter()) {
            if !is_after(*own, of_impl) && is_after(*wanted, of_trait) {
                return true;
            }
        }
        for pair in ty.children().zip(other.children()) {
            walk.push(pair);
        }
    }
    false
}

/// Counting from 1.
fn last_bound(regions: &[Region]) -> usize {
    let mut last = 0usize;
    for region in regions {
        if let Region::OfBound(index) = region {
            last = last.max(index.saturating_add(1));
        }
    }
    last
}

fn is_after(lifetime: Lifetime, inherited: usize) -> bool {
    matches!(lifetime, Lifetime::Declared(index) if index as usize >= inherited)
}

impl<'a> Values<'a> {
    /// How many lifetimes of a `for<'a>` a bound is for all of. Its arguments mention the last.
    pub fn bound_count(&self, arguments: &Arguments<'a>) -> usize {
        let mut count = last_bound(&arguments.regions);
        for root in &arguments.values {
            let mut walk = Preorder::new(root);
            while let Some(ty) = walk.next() {
                if let Some((_, inner)) = ty.as_added().spelled_out() {
                    count = count.max(last_bound(&inner.regions));
                    walk.enter_refs(&inner.values);
                } else if let Node::Family(_, types) = ty.as_added() {
                    walk.enter_refs(types);
                }
            }
        }
        count
    }

    pub fn regions_in(&self, root: &Value<'a>) -> Vec<Region> {
        let (mut walk, mut regions) = (Preorder::new(root), Vec::new());
        while let Some(ty) = walk.next() {
            if let Some((_, arguments)) = ty.as_added().spelled_out() {
                for region in &arguments.regions {
                    if !regions.contains(region) {
                        regions.push(region.clone());
                    }
                }
                walk.enter_refs(&arguments.values);
            } else if let Node::Family(_, types) = ty.as_added() {
                walk.enter_refs(types);
            }
        }
        regions
    }
}
