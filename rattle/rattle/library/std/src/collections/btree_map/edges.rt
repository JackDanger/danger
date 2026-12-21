// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finding where a range of keys starts and ends.

ghost { from Rattle.core.specs.Sequences.Slice.Bound use Unbounded };
ghost { from Rattle.core.specs.Sequences.Slice use between };
ghost { from Rattle.std.specs.Collections.KeyRanges use at_key, in_range };
ghost {
  from Rattle.std.specs.Collections.Nodes.Edges use
    IsEndRun, IsLeafOf, Orders, Seeks, beside, count_below, cut_of, with_run
};
ghost { from Rattle.std.specs.Collections.RawTree use IsBoundary, IsValid, place, within };

use super::leaves::end_index;
use super::position::Path;
use super::ranges::Entries;
use super::row::Row;
use super::runs::Run;
use super::search::search_by;
use super::{Position, RawMap};
use crate::vec;
use core::cmp::Ordering;
use core::ops::Bound::{self, Excluded, Included, Unbounded};

/// A range's entries in one leaf, and the gaps around its others. Unlike a walk, it is returned in registers.
#[derive_where(Drop)]
struct Span<'a, K, V> {
    leaf: &'a Row<K, V>,
    from: usize,
    to: usize,
    start: Position,
    end: Position,
}

impl<K, V> RawMap<K, V> {
    /// The gap that follows the lower keys, and the equal one too if `is_after`.
    pub(crate) fn boundary_by<Q: Copy, F>(&self, key: Q, is_after: bool, compare: &F) -> Position
    where
        F: Fn(Q, &K) -> Ordering + Unconditional,
        ensures {
            (cmp : _) (query : _) → Seeks (F-Fn.post compare.now) key cmp query → IsValid cmp self.now
            → IsBoundary (beside is_after query) self.now result.field-0
        }
    {
        let (_, path, index) = self.edge(key, is_after, compare);
        path.after(index)
    }

    #[inline(always)]
    pub(super) fn entries_in<'k, E, F>(
        &self,
        start: Bound<&'k E>,
        end: Bound<&'k E>,
        compare: &F,
    ) -> Entries<'_, K, V>
    where
        F: Fn(&'k E, &K) -> Ordering + Unconditional,
        ensures {
            (cmp : _) (key_of : _) → Orders (F-Fn.post compare.now) cmp key_of → IsValid cmp self.now
            → result ≡ in_range cmp self.now.entries (at_key key_of start) (at_key key_of end)
        }
    {
        if let (Unbounded, Unbounded) = (start, end) {
            return Entries::new(self);
        }
        let span = self.span(start, end, compare);
        let run = Run::new(span.leaf, span.from, span.to);
        if let Unbounded = start {
            return Entries::of_parts(Run::empty(), self, span.start, span.end, run);
        }
        Entries::of_parts(run, self, span.start, span.end, Run::empty())
    }

    /// Its leaf is that of the start, or else of the end. A short range ends in the same leaf, so it looks there first.
    #[inline(always)]
    fn span<'k, E, F>(&self, start: Bound<&'k E>, end: Bound<&'k E>, compare: &F) -> Span<'_, K, V>
    where
        F: Fn(&'k E, &K) -> Ordering + Unconditional,
        requires bounded { start ≢ Unbounded ⊎ end ≢ Unbounded }
        ensures fits { result.to ≤ length result.leaf.now }
        ensures spans {
            (cmp : _) (key_of : _) → Orders (F-Fn.post compare.now) cmp key_of → IsValid cmp self.now
            → in_range cmp self.now.entries (at_key key_of start) (at_key key_of end)
              ≡ with_run start (between result.leaf.now result.from result.to)
                  (within self.now result.start.field-0 result.end.field-0)
        }
    {
        let (first, last) = (Position::first(), Position::last());
        let cut = cut_of(start, false).or(cut_of(end, true));
        let (key, is_after) = unsafe { cut.unwrap_unchecked() };
        let (leaf, path, index) = self.edge(key, is_after, compare);
        if let Unbounded = start {
            return Span {
                leaf,
                from: 0,
                to: index,
                start: first,
                end: path.first(),
            };
        }

        let count = leaf.len();
        let mut span = Span {
            leaf,
            from: index,
            to: count,
            start: path.last(),
            end: last,
        };
        let Some((key, is_after)) = cut_of(end, true) else {
            return span
        };
        span.to = count_before(leaf, self.len, key, is_after, compare);
        if span.to < count || count == self.len {
            span.end = first;
            return span;
        }
        span.end = self.boundary_by(key, is_after, compare);
        span
    }

    /// The leaf that has the gap, and how many of its entries precede that.
    #[inline(always)]
    fn edge<Q: Copy, F>(&self, key: Q, is_after: bool, compare: &F) -> (&Row<K, V>, Path, usize)
    where
        F: Fn(Q, &K) -> Ordering + Unconditional,
        ensures leaf { IsLeafOf self.now result.0.now result.1.digits result.1.shift }
        ensures inside { result.2 ≤ length result.0.now }
        ensures counts {
            (cmp : _) (query : _) → Seeks (F-Fn.post compare.now) key cmp query → IsValid cmp self.now
            → count_below (beside is_after query) self.now.entries ≡ place self.now result.1.digits + result.2
        }
    {
        let (mut node, mut path) = (&self.root, Path::root());
        loop {
            let index = count_before(&node.entries, self.len, key, is_after, compare);
            if node.children.len() == 0 {
                return (&node.entries, path, index);
            }
            node = vec::at(&node.children, index);
            path = path.to_child(index);
        }
    }

    /// The first leaf or the last, and the gap between it and the other entries.
    #[inline(always)]
    pub(super) fn end_run(&self, is_first: bool) -> (Run<'_, K, V>, Position)
        ensures { IsEndRun is_first self.now result.0 result.1.field-0 }
    {
        let (mut node, mut path) = (&self.root, Path::root());
        // On the way to the first leaf this is `path.last()`, which would cost a small map more.
        let mut after = Position::last();
        while node.children.len() > 0 {
            let index = end_index(&node.entries, is_first);
            node = vec::at(&node.children, index);
            path = path.to_child(index);
            after = Position::join(0, after);
        }
        let run = Run::new(&node.entries, 0, node.entries.len());
        if is_first {
            return (run, after);
        }
        (run, path.first())
    }
}

/// A bound's key, and whether its gap is after an equal one.
#[inline(always)]
fn cut_of<K>(bound: Bound<&K>, is_end: bool) -> Option<(&K, bool)>
    ensures { result ≡ cut_of bound is_end }
{
    match bound {
        Included(key) => Some((key, is_end)),
        Excluded(key) => Some((key, !is_end)),
        Unbounded => None,
    }
}

#[inline(always)]
fn count_before<K, V, Q: Copy, F>(
    entries: &Row<K, V>,
    total: usize,
    key: Q,
    is_after: bool,
    compare: &F,
) -> usize
where
    F: Fn(Q, &K) -> Ordering + Unconditional,
    ensures {
        (cmp : _) (query : _) → Seeks (F-Fn.post compare.now) key cmp query → specs.btree.Ascends cmp entries.now
        → result ≡ count_below (beside is_after query) entries.now
    }
    ensures fits { result ≤ length entries.now }
{
    // This shows the logic that the length is a `usize`.
    entries.len();
    match search_by(entries, total, &move |stored: &K| compare(key, stored)) {
        Ok(equal) => if is_after { equal + 1 } else { equal },
        Err(index) => index,
    }
}
