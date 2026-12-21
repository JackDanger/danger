// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Taking some entries out of a map.

ghost {
  from Rattle.std.specs.Collections.Extracting use EndsAt, Extracting, Extracts, StartsAt, TakesFrom
};
ghost { from Rattle.std.specs.Collections.Nodes.Balance use IsTree };
ghost { from Rattle.std.specs.Collections.Nodes.Edges use LendsRun, map_of };
ghost { from Rattle.std.specs.Collections.Nodes.Spots use LendsRow };
ghost { from Rattle.std.specs.Collections.Nodes use shape_of };
ghost { from Rattle.std.specs.Collections.RawTree use IsEnd, Removes, Tests, extracting };

use super::node::Node;
use super::position::Path;
use super::raw::one_fewer;
use super::row::Row;
use super::{BTreeMap, Position, RawMap, Sorted};
use crate::vec;
use core::hint::select_unpredictable;
use core::marker::Model;
use core::ops::RangeBounds;

/// The entries that are still to be tested are between these gaps.
#[derive(Clone, Copy)]
pub(crate) struct Untested {
    pub(crate) start: Position,
    pub(crate) end: Position,
}

impl Untested {
    #[inline]
    pub(crate) fn is_closed(self) -> bool
        ensures { result ≡ leb self.end.field-0 self.start.field-0 }
    {
        self.end.0 <= self.start.0
    }
}

impl<K: Drop, V: Drop> RawMap<K, V> {
    /// Removes the next entry that passes. It closes `rest` if the range runs out, or if more than a leaf changes. So
    /// a caller that gets an entry and a closed `rest` has to find both gaps again.
    #[partial]
    #[never_panics]
    pub(crate) fn remove_next<F>(&mut self, rest: &mut Untested, test: &mut F) -> Option<(K, V)>
    where
        F: FnMut(&K, &mut V) -> bool + Unconditional,
        ensures {
            Removes F-FnMut.post self.old self.new (rest.old.start.field-0, rest.old.end.field-0)
                (rest.new.start.field-0, rest.new.end.field-0) test.old result test.new
        }
    {
        let Untested { mut start, end } = *rest;
        rest.start = end;
        while start.0 < end.0 {
            let least = self.root.least_in_leaf();
            let (row, run) = first_run_mut(&mut self.root, start, end);
            let Some(index) = first_passing(row, run.from, run.to, test) else {
                start = run.until;
                continue;
            };

            let count = row.len();
            if !run.is_leaf || count <= least {
                return Some(self.remove_at(run.path.after(index + 1)));
            }
            rest.start = run.path.after(index);
            if run.to < count {
                rest.end = run.path.after(run.to - 1);
            }
            self.len = one_fewer(self.len);
            return Some(row.remove(index));
        }
        None
    }
}

/// Where a run is in its node, and the gap after it.
#[derive(Clone, Copy)]
struct Found {
    path: Path,
    is_leaf: bool,
    from: usize,
    to: usize,
    until: Position,
}

/// As a walk's `first_run`, but it lends the whole row.
#[inline(always)]
fn first_run_mut<K, V>(
    root: &mut Node<K, V>,
    start: Position,
    end: Position,
) -> (&mut Row<K, V>, Found)
    requires { IsTree (shape_of root.old) × start.field-0 < end.field-0 }
    ensures row { LendsRow root result.0 result.1.is_leaf }
    ensures run {
        let it = result.1 in
        LendsRun (map_of root.old) (map_of root.new) result.0 start.field-0 end.field-0 it.path.digits it.path.shift
            it.is_leaf it.from it.to it.until.field-0
    }
{
    let (mut node, mut path, mut until) = (root, Path::root(), end);
    loop {
        let count = node.entries.len();
        let from = path.index_of(start, count);
        if node.children.len() == 0 {
            let to = path.index_of(end, count);
            return (
                &mut node.entries,
                Found {
                    path,
                    is_leaf: true,
                    from,
                    to,
                    until,
                },
            );
        }
        let below = path.to_child(from);
        until = select_unpredictable(from < count, below.last(), until);
        if until.0 == start.0 {
            let (to, until) = (from + 1, start.after());
            return (
                &mut node.entries,
                Found {
                    path,
                    is_leaf: false,
                    from,
                    to,
                    until,
                },
            );
        }
        node = vec::at_mut(&mut node.children, from);
        path = below;
    }
}

/// The index of the first entry that passes.
#[partial]
#[never_panics]
#[inline(always)]
fn first_passing<K, V, F>(
    row: &mut Row<K, V>,
    from: usize,
    to: usize,
    test: &mut F,
) -> Option<usize>
where
    F: FnMut(&K, &mut V) -> bool + Unconditional,
    requires { from ≤ to × to ≤ length row.old }
    ensures keeps { length row.new ≡ length row.old }
    ensures fails { result ≡ None → Tests F-FnMut.post row.old row.new from to test.old None test.new }
    ensures passes {
        (index : ℕ) → result ≡ Some index
        → from ≤ index × index < to
          × (entry : K × V) × Tests F-FnMut.post row.old row.new from index test.old (Some entry) test.new
    }
{
    let mut index = from;
    while index < to {
        let (key, value) = row.at_mut(index);
        if test(key, value) {
            return Some(index);
        }
        index += 1;
    }
    None
}

impl<K: Ord + Drop, V: Drop> BTreeMap<K, V> {
    /// A backward range has no entries.
    pub fn extract_if<F, R>(&mut self, range: R, test: F) -> ExtractIf<'_, K, V, R, F>
    where
        F: FnMut(&K, &mut V) -> bool + Unconditional,
        R: RangeBounds<K> + Drop,
        ensures lends { (result.map ≡ self) × (result.range ≡ range) × (result.test ≡ test) }
        ensures starts { StartsAt K-Ord.cmp R-RangeBounds.starts_at result }
        ensures ends { EndsAt K-Ord.cmp R-RangeBounds.ends_at result }
    {
        let start = self.sorted.raw.start_at(range.start_bound());
        let end = self.sorted.raw.end_at(range.end_bound());
        ExtractIf {
            map: &mut self.sorted,
            range,
            rest: Untested { start, end },
            test,
        }
    }
}

impl<K: Ord + Drop, V: Drop> Sorted<K, V> {
    #[partial]
    #[never_panics]
    pub(crate) fn remove_next<R, F>(
        &mut self,
        range: &R,
        rest: &mut Untested,
        test: &mut F,
    ) -> Option<(K, V)>
    where
        R: RangeBounds<K>,
        F: FnMut(&K, &mut V) -> bool + Unconditional,
        requires { IsEnd K-Ord.cmp R-RangeBounds.ends_at range.now self.old rest.old.end.field-0 }
        ensures ends { IsEnd K-Ord.cmp R-RangeBounds.ends_at range.now self.new rest.new.end.field-0 }
        ensures extracts {
            (last : _)
            → Extracts K-Ord.cmp R-RangeBounds.ends_at F-FnMut.post
                (extracting self.old last rest.old.start.field-0 rest.old.end.field-0 range.now test.old) result
                (extracting self.new last rest.new.start.field-0 rest.new.end.field-0 range.now test.new)
        }
    {
        let entry = self.raw.remove_next(rest, test)?;
        if !rest.is_closed() {
            return Some(entry);
        }
        *rest = self.raw.untested_after(&entry.0, range.end_bound());
        Some(entry)
    }
}

#[keyed_by(Ord, RangeBounds)]
pub struct ExtractIf<'a, K: Ord, V, R: RangeBounds<K>, F> {
    map: &'a mut Sorted<K, V>,
    range: R,
    rest: Untested,
    test: F,

    ghost ends: { IsEnd K-Ord.cmp R-RangeBounds.ends_at range map.old rest.end.field-0 },
}

impl<'a, K: Ord, V, R: RangeBounds<K>, F> Model for ExtractIf<'a, K, V, R, F> {
    ghost Value = { Extracting K V R F };
    ghost ExtractIf = {
        λ map range rest test. extracting map.old map.new rest.start.field-0 rest.end.field-0 range test
    };
}

unsafe impl<
    #[may_dangle] 'a,
    #[may_dangle] K: Ord,
    #[may_dangle] V,
    #[may_dangle] R: RangeBounds<K> + Drop,
    #[may_dangle] F: Drop,
> Drop for ExtractIf<'a, K, V, R, F> {
    ghost dropped = { λ it. (it.map.new ≡ it.map.old) × F-Drop.dropped it.test };

    fn drop(&mut self);
}

impl<K: Ord + Drop, V: Drop, R, F> Iterator for ExtractIf<'_, K, V, R, F>
where
    R: RangeBounds<K>,
    F: FnMut(&K, &mut V) -> bool + Unconditional,
{
    type Item = (K, V);

    ghost next_gives = { Extracts K-Ord.cmp R-RangeBounds.ends_at F-FnMut.post };

    #[partial]
    #[never_panics]
    fn next(&mut self) -> Option<(K, V)> {
        self.map
            .remove_next(&self.range, &mut self.rest, &mut self.test)
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        (0, Some(self.map.raw.len()))
    }
}
