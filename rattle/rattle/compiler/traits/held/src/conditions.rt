// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a hidden type's arguments need, for it to have a marker.

ghost { from Rattle.types.specs.Arity use parameters_in };

use base::{ItemId, SmallVec};
use types::{Head, Lifetime, Table, Ty};
use walk::{Postorder, Step};

/// Each is a marker, on a parameter or on an associated type.
#[derive(Drop)]
pub struct Conditions {
    pub(crate) table: Table,
    pub(crate) all: Vec<(Ty, ItemId)>,
}

impl Conditions {
    pub(crate) fn none() -> Self
        ensures { parameters_in result.table ≡ 0 }
    {
        Conditions {
            table: Table::new(),
            all: Vec::new(),
        }
    }

    pub(crate) fn subjects(&self) -> Vec<Ty> {
        self.all.iter().map(|it| it.0).collect()
    }

    /// By each parameter's index, and sorted. It is `None` if one is on an associated type.
    pub fn on_parameters(&self) -> Option<Vec<(u32, ItemId)>> {
        let mut rule = Vec::new();
        for &(ty, marker) in &self.all {
            if !self.table.has(ty) {
                return None;
            }
            let Head::Parameter(index) = self.table.head_at(ty) else {
                return None;
            };
            rule.push((index, marker));
        }
        rule.sort_unstable_by_key(|it| (it.0, it.1.to_bits()));
        Some(rule)
    }

    /// Adds each as a bound, which is for all the lifetimes in its subject.
    pub fn as_bounds(&self, table: &mut Table) -> Option<Vec<Ty>> {
        let mut bounds = Vec::new();
        for &(ty, trait_id) in &self.all {
            let mut binds = 0;
            let subject = copy_binding(&self.table, ty, table, &mut binds)?;
            let head = Head::Bound {
                trait_id,
                binds,
                has_self: true,
            };
            bounds.push(table.try_push(head, &[], &[], &[subject])?);
        }
        Some(bounds)
    }
}

fn copy_binding(from: &Table, ty: Ty, table: &mut Table, binds: &mut u32) -> Option<Ty> {
    // It counts the binders inside the type that are around the current node.
    let (mut walk, mut depth) = (Postorder::new(ty), 0u32);
    loop {
        match walk.step() {
            Step::Enter(part) | Step::Leave(part) if !from.has(part) => return None,
            Step::Enter(part) => {
                depth = depth.saturating_add(binders_of(from.head_at(part)));
                walk.open(part, from.children_at(part));
            }
            Step::Leave(part) => {
                let (head, lifetimes) = (
                    from.head_at(part),
                    bind(from.lifetimes_at(part), depth, binds),
                );
                let copy = table.try_push(head, lifetimes.as_slice(), &[], walk.results())?;
                depth = depth.saturating_sub(binders_of(head));
                walk.finish(copy);
            }
            Step::Done => return Some(walk.result()),
        }
    }
}

fn binders_of(head: Head) -> u32 {
    u32::from(head.binds_lifetimes())
}

fn bind(written: &[Lifetime], depth: u32, binds: &mut u32) -> SmallVec<Lifetime> {
    let mut lifetimes = SmallVec::new();
    for &lifetime in written {
        if matches!(lifetime, Lifetime::HigherRanked { depth: own, .. } if own < depth) {
            lifetimes.push(lifetime);
        } else {
            lifetimes.push(Lifetime::HigherRanked {
                depth,
                index: *binds,
            });
            *binds = binds.saturating_add(1);
        }
    }
    lifetimes
}
