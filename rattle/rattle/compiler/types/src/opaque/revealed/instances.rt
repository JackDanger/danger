// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Copies a type from an item's table at some arguments, and keeps its lifetimes and levels.

ghost { from Rattle.types.specs.Table use Has };

use crate::{Head, Interner, Level, Lifetime, Table, Ty, levels_at};
use base::SmallVec;
use limits::UNREMEMBERED_COPIES;
use std::collections::HashMap;
use walk::{Postorder, Step};

/// One entry, outside its table.
#[derive(Clone, Drop)]
pub(super) struct Arguments {
    pub(super) head: Head,
    pub(super) lifetimes: Vec<Lifetime>,
    pub(super) levels: Vec<Option<Level>>,
    pub(super) terms: Vec<Ty>,
}

impl Arguments {
    pub(super) fn as_is(table: &Table, ty: Ty) -> Option<Self> {
        if !table.has(ty) {
            return None;
        }
        Some(Arguments {
            head: table.head_at(ty),
            lifetimes: table.lifetimes_at(ty).to_vec(),
            levels: table.levels(ty).to_vec(),
            terms: table.children_at(ty).to_vec(),
        })
    }

    /// With each child where `moved` says that it is.
    pub(super) fn of(table: &Table, ty: Ty, moved: &[Ty]) -> Option<Self> {
        let (mut entry, mut terms) = (Arguments::as_is(table, ty)?, Vec::new());
        for child in &entry.terms {
            terms.push(*moved.get(child.index() as usize)?);
        }
        entry.terms = terms;
        Some(entry)
    }

    pub(super) fn make(&self, to: &mut Interner) -> Option<Ty> {
        to.try_add_with_levels(self.head, &self.lifetimes, &self.levels, &self.terms)
    }

    /// These are the arguments of the item whose table is `from`, and they are in `to`.
    pub(super) fn instantiate(
        &self,
        to: &mut Interner,
        from: &Table,
        ty: Ty,
        blank: Lifetime,
    ) -> Option<Ty> {
        // Each part comes with how many binders are around it.
        let (mut walk, mut copies) = (Postorder::new((ty, 0u32)), HashMap::new());
        let mut left = 0u32;
        loop {
            match walk.step() {
                Step::Enter(it)
                    if left > UNREMEMBERED_COPIES
                        && let Some(&copy) = copies.get(&key(it)) => { walk.finish(copy) }
                Step::Enter((part, _)) | Step::Leave((part, _)) if !from.has(part) => return None,
                Step::Enter((part, 0)) if from.children_at(part).is_empty() => {
                    walk.finish(self.instantiate_entry(to, from, part, &[], 0, blank)?);
                }
                Step::Enter((part, binders)) => {
                    let inside = binders_at(from.head_at(part), binders);
                    walk.open_with((part, binders), from.children_at(part), inside);
                }
                Step::Leave((part, binders)) => {
                    let terms = walk.results();
                    let copy = self.instantiate_entry(to, from, part, terms, binders, blank)?;
                    left = left.saturating_add(1);
                    if left > UNREMEMBERED_COPIES {
                        copies.insert(key((part, binders)), copy);
                    }
                    walk.finish(copy);
                }
                Step::Done => return Some(walk.result()),
            }
        }
    }

    fn instantiate_entry(
        &self,
        to: &mut Interner,
        from: &Table,
        part: Ty,
        terms: &[Ty],
        binders: u32,
        blank: Lifetime,
    ) -> Option<Ty>
        requires { Has from.now part }
    {
        let head = from.head_at(part);
        if let Head::Parameter(index) = head {
            return shifted(to, *self.terms.get(index as usize)?, binders);
        }

        let mut lifetimes = SmallVec::new();
        for &lifetime in from.lifetimes_at(part) {
            lifetimes.push(match lifetime {
                Lifetime::Declared(index) => match self.lifetimes.get(index as usize) {
                    Some(given) => given.under(binders_at(head, binders)),
                    None => blank,
                },
                Lifetime::Inferred => blank,
                other => other,
            });
        }
        let levels = levels_at(from.levels(part), &self.levels, None);
        to.try_add_with_levels(head, lifetimes.as_slice(), levels.as_slice(), terms)
    }

    fn inside(&self, outside: u32) -> u32 {
        binders_at(self.head, outside)
    }
}

/// How many binders are around an entry's lifetimes and its children.
fn binders_at(head: Head, outside: u32) -> u32 {
    outside.saturating_add(head.binds_lifetimes() as u32)
}

/// The same as making what [`Arguments::of`] gives.
pub(super) fn copy_entry(to: &mut Interner, from: &Table, ty: Ty, moved: &[Ty]) -> Option<Ty>
    requires { Has from.now ty }
{
    let mut terms = SmallVec::new();
    for child in from.children_at(ty) {
        terms.push(*moved.get(child.index() as usize)?);
    }
    let (lifetimes, levels) = (from.lifetimes_at(ty), from.levels(ty));
    to.try_add_with_levels(from.head_at(ty), lifetimes, levels, terms.as_slice())
}

/// Moves a type under `by` more binders.
fn shifted(to: &mut Interner, ty: Ty, by: u32) -> Option<Ty> {
    if by == 0 {
        return Some(ty);
    }

    let (mut walk, mut copies) = (Postorder::new((ty, 0u32)), HashMap::new());
    loop {
        match walk.step() {
            Step::Enter(it) if let Some(&copy) = copies.get(&key(it)) => walk.finish(copy),
            Step::Enter((part, own)) => {
                let entry = Arguments::as_is(to.table(), part)?;
                walk.open_with((part, own), &entry.terms, entry.inside(own));
            }
            Step::Leave((part, own)) => {
                let mut entry = Arguments::as_is(to.table(), part)?;
                entry.terms = walk.results().to_vec();
                entry.lifetimes = shifted_lifetimes(&entry.lifetimes, by, entry.inside(own));
                let copy = entry.make(to)?;
                copies.insert(key((part, own)), copy);
                walk.finish(copy);
            }
            Step::Done => return Some(walk.result()),
        }
    }
}

/// Those that the `own` innermost binders bind stay as they are.
fn shifted_lifetimes(lifetimes: &[Lifetime], by: u32, own: u32) -> Vec<Lifetime> {
    let mut all = Vec::new();
    for &lifetime in lifetimes {
        all.push(match lifetime {
            Lifetime::HigherRanked { depth, .. } if depth >= own => lifetime.under(by),
            other => other,
        });
    }
    all
}

fn key(part: (Ty, u32)) -> u64 {
    (part.0.index() as u64) * (1 << 32) + part.1 as u64
}
