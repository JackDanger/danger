// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a `RawMap` does with no order of its own. The dialect's map is built on these.

use super::editing::{after_split, cut_for};
use super::raw::{lose_one, one_more};
use super::search::NO_TREND;
use super::{Position, RawMap};
use crate::collections::focus::Held;

impl<K, V> RawMap<K, V> {
    #[inline]
    pub(crate) fn first_gap(&self) -> Position
        ensures { specs.raw_tree.place self.now result.field-0 ≡ 0 }
    {
        Position::first()
    }

    #[inline]
    pub(crate) fn last_gap(&self) -> Position
        ensures { specs.raw_tree.place self.now result.field-0 ≡ length self.now.entries }
    {
        Position::last()
    }

    #[inline]
    pub(super) fn hold_at(&mut self, position: Position) -> Option<Held<'_, K, V>>
        ensures valid { specs.raw_tree.KeepsValid self.old self.new }
        ensures lends { specs.raw_tree.HoldsAt self.old self.new position.field-0 result }
    {
        self.root.hold_at(position)
    }

    /// Returns where the entry ends up, since its node may split.
    #[inline(never)]
    pub(crate) fn insert_at(&mut self, gap: Position, entry: (K, V)) -> Position
        ensures inserts {
            self.new.entries ≡ specs.nodes.inserted_at self.old.entries (self.old.rank gap.field-0) entry
        }
        ensures place {
            specs.raw_tree.IsAt self.new result.field-0 (min (self.old.rank gap.field-0) (length self.old.entries))
        }
        ensures valid {
            (cmp : _) → specs.cmp.IsTotalOrder cmp → specs.raw_tree.IsValid cmp self.old
            → specs.raw_tree.IsGap (cmp entry.0) self.old gap.field-0 → specs.raw_tree.IsValid cmp self.new
        }
    {
        self.len = one_more(self.len);
        let position = self.root.insert_at(gap, entry);
        if !self.root.is_too_full() {
            return position;
        }
        let kept = cut_for(position);
        self.root.grow(kept);
        after_split(0, kept, position)
    }
}

impl<K: Drop, V: Drop> RawMap<K, V> {
    pub(crate) fn remove_at(&mut self, position: Position) -> (K, V)
        ensures valid { specs.raw_tree.KeepsValid self.old self.new }
        ensures counts { self.new.len ≡ length self.new.entries }
        ensures takes {
            (index : ℕ) → specs.raw_tree.IsAt self.old position.field-0 index
            → specs.entries.TakesAt self.old.entries self.new.entries index result
        }
        panics_only_if { specs.raw_tree.NamesNone self.old position.field-0 ⊎ bounds-panic }
    {
        let entry = self.root.remove_at(position);
        lose_one(&mut self.root, &mut self.len);
        entry
    }

    #[partial]
    #[never_panics]
    pub(crate) fn split_off_at(&mut self, gap: Position) -> RawMap<K, V>
        ensures kept { specs.raw_tree.KeepsValid self.old self.new }
        ensures moved { specs.raw_tree.KeepsValid self.old result }
        ensures front { self.new.entries ≡ take (self.old.rank gap.field-0) self.old.entries }
        ensures back { result.entries ≡ drop (self.old.rank gap.field-0) self.old.entries }
    {
        if self.len() == 0 {
            return RawMap::new();
        }
        let mut root = self.root.split_off(gap);
        root.shrink_all();
        self.root.shrink_all();

        let len = root.count();
        self.len = self.len.wrapping_sub(len);
        RawMap {
            root,
            len,
            insertions: NO_TREND,
            removals: NO_TREND,
        }
    }

    #[partial]
    #[never_panics]
    pub(crate) fn keep_if<F: FnMut(&K, &mut V) -> bool + Unconditional + Drop>(
        &mut self,
        mut keep: F,
    )
        ensures valid { specs.raw_tree.KeepsValid self.old self.new }
        ensures retains {
            (after : F) × specs.sifting.Sifts F-FnMut.post keep self.old.entries self.new.entries after
                × F-Drop.dropped after
        }
    {
        if self.len == 0 {
            return;
        }
        self.len = self.root.retain(&mut keep);
        self.root.shrink_all();
    }
}
