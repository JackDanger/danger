// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Walking a trait's supertraits, which are among its parts.

ghost { from Rattle.resolve.specs.Terms use HasTrait };
ghost { from Rattle.types.specs.Closure.Closed use HasTraits };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Quantifiers use All };
ghost { from std.List use map };

use crate::terms::TraitBound;
use crate::{Definitions, Error};
use base::ItemId;
use limits::Limit;
use std::collections::HashSet;
use std::marker::Model;
use std::ops::Range;
use traits::Repeats;
use types::{Head, Item, ItemKind, Items, Lifetime, Outlives, Part, Table, Ty};
use walk::{Preorder, Seen};

/// Visits a trait's parts, and the parts of each that its caller enters. A `T` stands for a trait.
///
/// Contracts see the traits whose parts are being visited, with the innermost first.
#[derive(Drop)]
pub(crate) struct Parts<T: Copy> {
    levels: Preorder<Level<T>>,
}

#[derive(Clone, Copy)]
struct Level<T> {
    whole: T,
    /// Its index among the parts of the trait that led to it. The root has none.
    index: Option<u32>,
    next: u32,
    end: u32,
}

#[derive(Clone, Copy)]
pub(crate) enum Visit<T> {
    /// The trait's part at this index.
    Part(T, u32),
    /// No part is left of the trait, which was entered as the part at this index.
    End(T, u32),
}

impl<T: Copy> Model for Parts<T> {
    ghost Value = { List T };

    ghost Parts = {
        λ levels. map (λ level. level.whole) levels
    };
}

impl<T: Copy> Parts<T> {
    ghost { from Rattle.resolve.specs.Supertraits use IsAmong, KeepsSome, visited };

    pub(crate) fn new(root: T, parts: Range<u32>) -> Self
        ensures { result ≡ [ root ] }
    {
        Parts {
            levels: Preorder::new(Level {
                whole: root,
                index: None,
                next: parts.start,
                end: parts.end,
            }),
        }
    }

    /// It is `None` once the root has no part left.
    pub(crate) fn next(&mut self) -> Option<Visit<T>>
        ensures visits { IfSome result (λ it. IsAmong self.old (visited it)) }
        ensures keeps { KeepsSome self.old self.new }
    {
        let level = self.levels.next()?;
        if level.next >= level.end {
            return Some(Visit::End(level.whole, level.index?));
        }

        self.levels.push(Level {
            next: level.next + 1,
            ..level
        });
        Some(Visit::Part(level.whole, level.next))
    }

    /// The same, without the ends.
    pub(crate) fn next_part(&mut self) -> Option<(T, u32)>
        ensures visits { IfSome result (λ it. IsAmong self.old it.0) }
        ensures keeps { KeepsSome self.old self.new }
    {
        loop {
            if let Visit::Part(whole, index) = self.next()? {
                return Some((whole, index));
            }
        }
    }

    /// The part at `index` is `whole`, and its own `parts` come next.
    pub(crate) fn enter(&mut self, index: u32, whole: T, parts: Range<u32>)
        ensures { self.new ≡ whole ∷ self.old }
    {
        self.levels.push(Level {
            whole,
            index: Some(index),
            next: parts.start,
            end: parts.end,
        });
    }

    /// Skips the rest of the innermost trait, and gives its index unless it is the root.
    pub(crate) fn leave(&mut self) -> Option<u32>
        ensures { KeepsSome self.old self.new }
    {
        self.levels.next()?.index
    }
}

/// A trait and then its supertraits. One that has several routes may come more than once.
#[derive(Drop)]
pub(crate) struct Supertraits<'a> {
    definitions: &'a Definitions,
    root: Option<ItemId>,
    parts: Parts<ItemId>,
    seen: Seen<ItemId>,
    ghost has_traits: { HasTraits definitions.now.items },
    ghost has_root: { (id : _) → root ≡ Some id → HasTrait definitions.now.items id },
    ghost has_open: { All (HasTrait definitions.now.items) parts },
}

impl<'a> Supertraits<'a> {
    pub(crate) fn new(definitions: &'a Definitions, trait_id: ItemId) -> Self
        requires given { HasTrait definitions.now.items trait_id }
        requires traits { HasTraits definitions.now.items }
        ensures { result.definitions.now.items ≡ definitions.now.items }
    {
        Supertraits {
            definitions,
            root: Some(trait_id),
            parts: Parts::new(trait_id, 0..definitions.part_count(trait_id)),
            seen: Seen::new(),
        }
    }

    pub(crate) fn next(&mut self) -> Option<ItemId>
        ensures items { self.new.definitions.now.items ≡ self.old.definitions.now.items }
        ensures has { IfSome result (HasTrait self.old.definitions.now.items) }
    {
        if let Some(root) = self.root {
            self.root = None;
            return Some(root);
        }
        loop {
            let (trait_id, index) = self.parts.next_part()?;
            if let Some(supertrait) = self.definitions.supertrait(trait_id, index)
                && self.seen.is_new(supertrait)
            {
                let count = self.definitions.part_count(supertrait);
                self.parts.enter(index, supertrait, 0..count);
                return Some(supertrait);
            }
        }
    }

    /// Skips the supertraits of the last trait, and gives its index among the parts of the trait that
    /// led to it. Another call does the same for that trait.
    pub(crate) fn leave(&mut self) -> Option<u32>
        ensures { self.new.definitions.now.items ≡ self.old.definitions.now.items }
    {
        self.parts.leave()
    }
}

/// Adds those that a trait lists itself.
pub(crate) fn push_supertraits(item: &Item, ids: &mut Vec<ItemId>) {
    if let ItemKind::Trait(it) = item.kind() {
        for part in it.parts() {
            ids.extend(supertrait_in(item.table(), part));
        }
    }
}

/// The supertraits of these traits, at any distance. A `dyn` lists those beside the ones that it names.
pub fn implied_traits(items: &Items, mut pending: Vec<ItemId>) -> HashSet<ItemId> {
    let (mut implied, mut direct) = (HashSet::new(), Vec::new());
    while let Some(id) = pending.pop() {
        if let Some(item) = items.find(id) {
            push_supertraits(item, &mut direct);
        }
        while let Some(parent) = direct.pop() {
            if implied.insert(parent) {
                pending.push(parent);
            }
        }
    }
    implied
}

fn supertrait_in(table: &Table, part: &Part) -> Option<ItemId> {
    if let Part::Witness(bound) = *part
        && table.has(bound)
        && let Head::Bound { trait_id, .. } = table.head_at(bound)
        && table.children_at(bound).first()?.index() == 0
    {
        return Some(trait_id);
    }
    None
}

/// Whether one of their traits, or a supertrait, says `Self: 'static`.
pub(crate) fn is_any_static(items: &Items, bounds: &[TraitBound]) -> bool {
    let mut pending = Vec::new();
    for bound in bounds {
        pending.push(bound.trait_id);
    }

    let wanted = Outlives::Type(Ty::from_index(0), Lifetime::Static);
    any_outlives(items, pending, Some(wanted))
}

/// Whether one of these traits, or a supertrait, has this lifetime bound, or else any.
pub(crate) fn any_outlives(
    items: &Items,
    mut pending: Vec<ItemId>,
    wanted: Option<Outlives>,
) -> bool {
    let mut seen = Seen::new();
    while let Some(id) = pending.pop() {
        if seen.is_new(id)
            && let Some(item) = items.find(id)
        {
            let bounds = item.generics().outlives();
            let has_one = match &wanted {
                Some(bound) => bounds.contains(bound),
                None => !bounds.is_empty(),
            };
            if has_one {
                return true;
            }
            push_supertraits(item, &mut pending);
        }
    }
    false
}

/// How many bounds a type with these traits is assumed to have. It stops once that passes `most`.
pub(crate) fn implied_count(items: &Items, mut pending: Vec<ItemId>, most: usize) -> usize {
    let (mut count, mut repeats) = (0usize, Repeats::new());
    while let Some(id) = pending.pop() {
        if count <= most
            && !repeats.is_repeat(items, id, Ty::from_index(0))
            && let Some(item) = items.find(id)
        {
            count = count.saturating_add(1);
            push_supertraits(item, &mut pending);
        }
    }
    count
}

/// For whatever follows every route to a supertrait, as a `dyn` and a returned `impl Trait` do.
pub(crate) fn check_routes(items: &Items, trait_id: ItemId) -> Result<(), Error> {
    let (mut pending, mut seen) = (vec![trait_id], Seen::new());
    let mut left = items.limits().max_implied_bounds;
    while let Some(id) = pending.pop() {
        if !seen.is_new(id) {
            left = left
                .checked_sub(1)
                .ok_or(Error::Reached(Limit::ImpliedBounds))?;
        }
        if let Some(item) = items.find(id) {
            push_supertraits(item, &mut pending);
        }
    }
    Ok(())
}
