// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The entries of one node that a walk has left.

ghost { from Rattle.core.specs.Sequences.Slice use between };
ghost { from Rattle.std.specs.Collections.BTree use both_now };
ghost { from Rattle.std.specs.Collections.Nodes.Gaps use run };

use super::row::Row;
use core::marker::Model;
use core::slice;

/// Entries that are next to each other in a node, and in the map. It ends where its keys do.
#[derive_where(Clone, Copy)]
pub(super) struct Run<'a, K, V> {
    keys: &'a [K],
    values: &'a [V],
    start: usize,

    ghost fits: { length keys.now ≤ length values.now },
}

impl<'a, K, V> Model for Run<'a, K, V> {
    ghost Value = { List (K × V) };
    ghost Run = { λ keys values start. run keys.now values.now start };
}

impl<'a, K, V> Run<'a, K, V> {
    #[inline(always)]
    pub(super) fn empty() -> Self
        ensures { result ≡ [] }
    {
        Run {
            keys: slice::empty(),
            values: slice::empty(),
            start: 0,
        }
    }

    #[inline(always)]
    pub(super) fn new(entries: &'a Row<K, V>, start: usize, end: usize) -> Self
        requires { end ≤ length entries.now }
        ensures { result ≡ between entries.now start end }
    {
        Run {
            keys: entries.keys().split_at(end).0,
            values: entries.values(),
            start,
        }
    }

    #[inline(always)]
    pub(super) fn is_empty(self) -> bool
        ensures { result ≡ eqb (length self) 0 }
    {
        self.start >= self.keys.len()
    }

    /// Gives away the later half of its entries.
    #[inline(always)]
    pub(super) fn give_half(&mut self) -> Self
        requires { 0 < length self.old }
        ensures { self.old ≡ self.new ++ result }
        ensures any { 0 < length result }
    {
        let start = self.start + (self.keys.len() - self.start) / 2;
        let rest = Run { start, ..*self };
        self.keys = self.keys.split_at(start).0;
        rest
    }

    #[inline(always)]
    pub(super) fn len(self) -> usize
        ensures { result ≡ length self }
    {
        self.keys.len().saturating_sub(self.start)
    }

    /// Its first keys, and at least their values.
    #[inline(always)]
    pub(super) fn take(&mut self, count: usize) -> (&'a [K], &'a [V])
        requires { 0 < count × count ≤ length self.old }
        ensures counts { (length result.0.now ≡ count) × count ≤ length result.1.now }
        ensures parts { (specs.sides.paired result ≡ take count self.old) × (self.new ≡ drop count self.old) }
    {
        let (keys, values) = (
            self.keys.split_at(self.start).1,
            self.values.split_at(self.start).1,
        );
        self.start += count;
        (keys.split_at(count).0, values)
    }

    #[inline(always)]
    pub(super) fn keys(self) -> &'a [K]
        ensures { result.now ≡ specs.btree.keys self }
    {
        self.keys.split_at(self.start.min(self.keys.len())).1
    }

    #[inline(always)]
    pub(super) fn next(&mut self) -> Option<(&'a K, &'a V)>
        ensures { specs.iter.YieldsFirstBy both_now self.old result self.new }
    {
        let index = self.start;
        if index >= self.keys.len() {
            return None;
        }
        self.start = index + 1;
        Some((&self.keys[index], &self.values[index]))
    }

    #[inline(always)]
    pub(super) fn next_back(&mut self) -> Option<(&'a K, &'a V)>
        ensures { specs.iter.YieldsLastBy both_now self.old result self.new }
    {
        let keys = self.keys;
        if self.start >= keys.len() {
            return None;
        }
        let index = keys.len() - 1;
        self.keys = keys.split_at(index).0;
        Some((&keys[index], &self.values[index]))
    }
}
