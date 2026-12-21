// Modified by Anthropic, 2026-12-14

//! Indexing by a pair of bounds.

use super::SliceIndex;
use crate::ops::{Bound, Range};

type Bounds = (Bound<usize>, Bound<usize>);

/// The range that they give among so many indices, if it fits.
#[inline]
fn range_of(bounds: Bounds, len: usize) -> Option<Range<usize>>
    ensures {
        let start = specs.bound.first_index bounds.0 in
        let end = specs.bound.end_index len bounds.1 in
        specs.slice.Gets (start ≤ end × end ≤ len) (λ it. (it.start ≡ start) × (it.end ≡ end)) result
    }
{
    let end = match bounds.1 {
        Bound::Included(last) if last < len => last + 1,
        Bound::Excluded(end) if end <= len => end,
        Bound::Unbounded => len,
        _ => return None,
    };
    let start = match bounds.0 {
        Bound::Included(first) if first <= end => first,
        Bound::Excluded(before) if before < end => before + 1,
        Bound::Unbounded => 0,
        _ => return None,
    };
    Some(start..end)
}

impl<'a, T> SliceIndex<&'a [T]> for Bounds {
    type Output = &'a [T];

    ghost fits = {
        λ it slice.
            specs.slice.IsRange slice.now (specs.bound.first_index it.0)
                (specs.bound.end_index (length slice.now) it.1)
    };
    ghost picks = {
        λ it slice part.
            part.now
            ≡ specs.slice.between slice.now (specs.bound.first_index it.0)
                (specs.bound.end_index (length slice.now) it.1)
    };

    #[inline]
    fn get(self, slice: &'a [T]) -> Option<&'a [T]> {
        Some(range_of(self, slice.len())?.index(slice))
    }

    #[inline]
    fn index(self, slice: &'a [T]) -> &'a [T] {
        match range_of(self, slice.len()) {
            Some(range) => range.index(slice),
            None => unreachable!(),
        }
    }
}

impl<'a, T> SliceIndex<&'a mut [T]> for Bounds {
    type Output = &'a mut [T];

    ghost fits = {
        λ it slice.
            specs.slice.IsRange slice.old (specs.bound.first_index it.0)
                (specs.bound.end_index (length slice.old) it.1)
    };
    ghost picks = {
        λ it slice part.
            specs.slice.LendsBetween slice (specs.bound.first_index it.0)
                (specs.bound.end_index (length slice.old) it.1) part
    };
    ghost is_kept = { specs.slice.IsKept };

    #[inline]
    fn get(self, slice: &'a mut [T]) -> Option<&'a mut [T]> {
        Some(range_of(self, slice.len())?.index(slice))
    }

    #[inline]
    fn index(self, slice: &'a mut [T]) -> &'a mut [T] {
        match range_of(self, slice.len()) {
            Some(range) => range.index(slice),
            None => unreachable!(),
        }
    }
}
