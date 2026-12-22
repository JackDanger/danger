// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The ranges that select some of a `BTreeMap`'s keys.

ghost {
  from Rattle.core.specs.Sequences.Slice.Bound use
    Bound, Excluded, Included, Unbounded, read, through
};
ghost {
  from Rattle.std.specs.Collections.KeyRanges use at_key, end_in, in_range, is_backward, start_in
};
ghost { from Rattle.std.specs.Collections.Nodes.Edges use beside, count_below };
ghost { from Rattle.std.specs.Collections.RawTree use IsValid, place };

use super::{Position, RawMap, Untested};
use core::marker::Model;
use core::ops::Bound::{self, Excluded, Included, Unbounded};
use core::ops::{Range, RangeBounds, RangeFrom, RangeFull, RangeInclusive, RangeTo, RangeToInclusive};

/// The map checks the ends by its own order, which may have a name.
pub trait KeyRange<K> {
    ghost start: { Self → Bound K };
    ghost end: { Self → Bound K };

    fn ends(range: &Self) -> Ends<'_, K>
        ensures { result ≡ (start range.now, end range.now) };
}

#[derive_where(Drop)]
pub struct Ends<'a, K> {
    start: Bound<&'a K>,
    end: Bound<&'a K>,
}

impl<'a, K> Model for Ends<'a, K> {
    ghost Value = { Bound K × Bound K };
    ghost Ends = { λ start end. (read start, read end) };
}

#[inline]
fn checked_ends<K: Ord, R: KeyRange<K>>(range: &R) -> Ends<'_, K>
    ensures { result ≡ (R-KeyRange.start range.now, R-KeyRange.end range.now) }
    panics_only_if {
        (is_backward K-Ord.cmp (R-KeyRange.start range.now) (R-KeyRange.end range.now) ≡ true) ⊎ bounds-panic
    }
{
    let ends = R::ends(range);
    if is_backward(ends.start, ends.end) {
        core::panicking::abort("the range starts after its end");
    }
    ends
}

#[inline]
fn is_backward<K: Ord>(start: Bound<&K>, end: Bound<&K>) -> bool
    ensures { result ≡ is_backward K-Ord.cmp (read start) (read end) }
{
    match start {
        Included(start) => match end {
            Included(end) | Excluded(end) => return K::cmp(start, end).is_gt(),
            Unbounded => return false,
        },
        Excluded(start) => match end {
            Included(end) => return K::cmp(start, end).is_gt(),
            Excluded(end) => return !K::cmp(start, end).is_lt(),
            Unbounded => return false,
        },
        Unbounded => return false,
    }
}

impl<K> KeyRange<K> for Range<K> {
    ghost start = { λ it. Included it.start };
    ghost end = { λ it. Excluded it.end };

    fn ends(range: &Self) -> Ends<'_, K> {
        Ends { start: Included(&range.start), end: Excluded(&range.end) }
    }
}

impl<K> KeyRange<K> for RangeInclusive<K> {
    ghost start = { λ it. Included it.start };
    ghost end = { λ it. through it.end it.is_exhausted };

    fn ends(range: &Self) -> Ends<'_, K> {
        Ends { start: Included(range.start()), end: RangeBounds::<K>::end_bound(range) }
    }
}

impl<K> KeyRange<K> for RangeFrom<K> {
    ghost start = { λ it. Included it.start };
    ghost end = { λ _. Unbounded };

    fn ends(range: &Self) -> Ends<'_, K> {
        Ends { start: Included(&range.start), end: Unbounded }
    }
}

impl<K> KeyRange<K> for RangeTo<K> {
    ghost start = { λ _. Unbounded };
    ghost end = { λ it. Excluded it.end };

    fn ends(range: &Self) -> Ends<'_, K> {
        Ends { start: Unbounded, end: Excluded(&range.end) }
    }
}

impl<K> KeyRange<K> for RangeToInclusive<K> {
    ghost start = { λ _. Unbounded };
    ghost end = { λ it. Included it.end };

    fn ends(range: &Self) -> Ends<'_, K> {
        Ends { start: Unbounded, end: Included(&range.end) }
    }
}

impl<K> KeyRange<K> for RangeFull {
    ghost start = { λ _. Unbounded };
    ghost end = { λ _. Unbounded };

    fn ends(_range: &Self) -> Ends<'_, K> {
        Ends { start: Unbounded, end: Unbounded }
    }
}

impl<K, E: End<K>> KeyRange<K> for (Bound<E>, Bound<E>) {
    ghost start = { λ it. at_key E-End.key it.0 };
    ghost end = { λ it. at_key E-End.key it.1 };

    fn ends(range: &Self) -> Ends<'_, K> {
        Ends { start: at_key(&range.0), end: at_key(&range.1) }
    }
}

/// A key, or a reference to one.
pub trait End<K> {
    ghost key: { Self → K };

    fn key(end: &Self) -> &K
        ensures { result.now ≡ key end.now };
}

impl<K> End<K> for K {
    ghost key = { λ it. it };

    fn key(end: &K) -> &K {
        end
    }
}

impl<K> End<K> for &K {
    ghost key = { λ it. it.now };

    fn key(end: &Self) -> &K {
        *end
    }
}

fn at_key<K, E: End<K>>(bound: &Bound<E>) -> Bound<&K>
    ensures { read result ≡ at_key E-End.key bound.now }
{
    match bound {
        Included(end) => Included(E::key(end)),
        Excluded(end) => Excluded(E::key(end)),
        Unbounded => Unbounded,
    }
}

impl<K: Ord, V> RawMap<K, V> {
    /// An empty map doesn't check the range.
    #[inline(always)]
    pub(super) fn range<R: KeyRange<K>>(&self, range: &R) -> super::Range<'_, K, V>
        ensures {
            IsValid K-Ord.cmp self.now
            → result ≡ in_range K-Ord.cmp self.now.entries (R-KeyRange.start range.now) (R-KeyRange.end range.now)
        }
        ensures fits { self.now.len < 2 ^ 64 }
        panics_only_if {
            (is_backward K-Ord.cmp (R-KeyRange.start range.now) (R-KeyRange.end range.now) ≡ true) ⊎ bounds-panic
        }
    {
        let ends = if self.len() == 0 { Ends { start: Unbounded, end: Unbounded } } else { checked_ends(range) };
        self.range_by(ends.start, ends.end, &|key: &K, stored: &K| K::cmp(key, stored))
    }

    /// An empty map doesn't check the range.
    #[inline]
    pub(super) fn gaps_of<R: KeyRange<K>>(&self, range: &R) -> (Position, Position)
        ensures {
            IsValid K-Ord.cmp self.now
            → (place self.now result.0.field-0 ≡ start_in K-Ord.cmp self.now.entries (R-KeyRange.start range.now))
              × (place self.now result.1.field-0 ≡ end_in K-Ord.cmp self.now.entries (R-KeyRange.end range.now))
        }
        ensures fits { self.now.len < 2 ^ 64 }
        panics_only_if {
            (is_backward K-Ord.cmp (R-KeyRange.start range.now) (R-KeyRange.end range.now) ≡ true) ⊎ bounds-panic
        }
    {
        if self.len() == 0 {
            return (self.first_gap(), self.first_gap());
        }
        let ends = checked_ends(range);
        (self.start_at(ends.start), self.end_at(ends.end))
    }

    /// The gap that follows the lower keys, and the equal one too if `is_after`.
    #[inline]
    pub(super) fn boundary(&self, key: &K, is_after: bool) -> Position
        ensures {
            IsValid K-Ord.cmp self.now
            → place self.now result.field-0 ≡ count_below (beside is_after (K-Ord.cmp key.now)) self.now.entries
        }
    {
        self.boundary_by(key, is_after, &|key: &K, stored: &K| K::cmp(key, stored))
    }

    #[inline]
    pub(crate) fn start_at(&self, start: Bound<&K>) -> Position
        ensures {
            IsValid K-Ord.cmp self.now → place self.now result.field-0
                ≡ start_in K-Ord.cmp self.now.entries (read start)
        }
    {
        match start {
            Included(key) => return self.boundary(key, false),
            Excluded(key) => return self.boundary(key, true),
            Unbounded => return self.first_gap(),
        }
    }

    #[inline]
    pub(crate) fn end_at(&self, end: Bound<&K>) -> Position
        ensures {
            IsValid K-Ord.cmp self.now → place self.now result.field-0 ≡ end_in K-Ord.cmp self.now.entries (read end)
        }
    {
        match end {
            Included(key) => return self.boundary(key, true),
            Excluded(key) => return self.boundary(key, false),
            Unbounded => return self.last_gap(),
        }
    }

    /// It stays a call, so that `extract_if` doesn't compile it again for each test.
    #[inline(never)]
    pub(super) fn untested_after(&self, key: &K, end: Bound<&K>) -> Untested
        ensures starts {
            IsValid K-Ord.cmp self.now
            → place self.now result.start.field-0 ≡ count_below (beside true (K-Ord.cmp key.now)) self.now.entries
        }
        ensures ends {
            IsValid K-Ord.cmp self.now
            → place self.now result.end.field-0 ≡ end_in K-Ord.cmp self.now.entries (read end)
        }
    {
        Untested {
            start: self.boundary(key, true),
            end: self.end_at(end),
        }
    }
}
