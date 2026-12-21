// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `&slice[range]` and `slice.get(index)`.

use super::MutSlice;
use crate::ops::{Range, RangeFrom, RangeFull, RangeInclusive, RangeTo, RangeToInclusive};

/// A position or a range in an `S`, which is a `&[T]`, a `&mut [T]` or a `&str`.
#[lang = "subslice"]
pub trait SliceIndex<S> {
    type Output;

    /// It is in bounds.
    ghost fits: { Self → S → Type 0 } = { λ _ _. ⊥ };
    ghost picks: { Self → S → Self-Output → Type 0 } = { λ _ _ _. ⊤ };
    /// What `get` says of the slice when the index doesn't fit.
    ghost is_kept: { S → Type 0 } = { λ _. ⊤ };

    fn get(self, slice: S) -> Option<Self::Output>
        ensures { specs.slice.GetsOr (fits self slice) (picks self slice) (is_kept slice) result };

    fn index(self, slice: S) -> Self::Output
        requires { fits self slice }
        ensures { picks self slice result };
}

/// `&slice[range]` in the Rust dialect.
#[lang = "checked_subslice"]
#[inline]
#[track_caller]
pub fn checked_subslice<I: SliceIndex<S>, S>(range: I, slice: S) -> I::Output
    ensures fits { I-SliceIndex.fits range slice }
    ensures picks { I-SliceIndex.picks range slice result }
    panics_only_if { ¬ I-SliceIndex.fits range slice ⊎ bounds-panic }
{
    match range.get(slice) {
        Some(picked) => picked,
        None => crate::panicking::abort("range out of bounds, or not on a char boundary"),
    }
}

/// The length shows that this doesn't overflow.
#[inline]
pub(crate) fn after(last: usize, len: usize) -> usize
    requires { last < len }
    ensures { result ≡ last + 1 }
{
    last + 1
}

// ---- Shared slices

impl<'a, T> SliceIndex<&'a [T]> for usize {
    type Output = &'a T;

    ghost fits = { λ index slice. index < length slice.now };
    ghost picks = { λ index slice element. specs.slice.HasAt slice.now index element.now };

    #[inline]
    fn get(self, slice: &'a [T]) -> Option<&'a T> {
        if self >= slice.len {
            return None;
        }
        Some(&slice[self])
    }

    #[inline]
    fn index(self, slice: &'a [T]) -> &'a T {
        &slice[self]
    }
}

impl<'a, T> SliceIndex<&'a [T]> for Range<usize> {
    type Output = &'a [T];

    ghost fits = { λ range slice. specs.slice.IsRange slice.now range.start range.end };
    ghost picks = { λ range slice part. part.now ≡ specs.slice.between slice.now range.start range.end };

    #[inline]
    fn get(self, slice: &'a [T]) -> Option<&'a [T]> {
        if self.start > self.end || self.end > slice.len() {
            return None;
        }
        Some(between(slice, self.start, self.end))
    }

    #[inline]
    fn index(self, slice: &'a [T]) -> &'a [T] {
        between(slice, self.start, self.end)
    }
}

impl<'a, T> SliceIndex<&'a [T]> for RangeFrom<usize> {
    type Output = &'a [T];

    ghost fits = { λ range slice. range.start ≤ length slice.now };
    ghost picks = { λ range slice part. part.now ≡ drop range.start slice.now };

    #[inline]
    fn get(self, slice: &'a [T]) -> Option<&'a [T]> {
        if self.start > slice.len() {
            return None;
        }
        Some(slice.split_at(self.start).1)
    }

    #[inline]
    fn index(self, slice: &'a [T]) -> &'a [T] {
        slice.split_at(self.start).1
    }
}

impl<'a, T> SliceIndex<&'a [T]> for RangeTo<usize> {
    type Output = &'a [T];

    ghost fits = { λ range slice. range.end ≤ length slice.now };
    ghost picks = { λ range slice part. part.now ≡ take range.end slice.now };

    #[inline]
    fn get(self, slice: &'a [T]) -> Option<&'a [T]> {
        if self.end > slice.len() {
            return None;
        }
        Some(slice.split_at(self.end).0)
    }

    #[inline]
    fn index(self, slice: &'a [T]) -> &'a [T] {
        slice.split_at(self.end).0
    }
}

impl<'a, T> SliceIndex<&'a [T]> for RangeToInclusive<usize> {
    type Output = &'a [T];

    ghost fits = { λ range slice. range.end < length slice.now };
    ghost picks = { λ range slice part. part.now ≡ take (range.end + 1) slice.now };

    #[inline]
    fn get(self, slice: &'a [T]) -> Option<&'a [T]> {
        if self.end >= slice.len() {
            return None;
        }
        Some(slice.split_at(after(self.end, slice.len())).0)
    }

    #[inline]
    fn index(self, slice: &'a [T]) -> &'a [T] {
        slice.split_at(after(self.end, slice.len())).0
    }
}

impl<'a, T> SliceIndex<&'a [T]> for RangeInclusive<usize> {
    type Output = &'a [T];

    ghost fits = { λ range slice. specs.slice.IsRange slice.now range.start (range.end + 1) };
    ghost picks = {
        λ range slice part.
            let start = specs.slice.start_through range.start range.end range.is_exhausted in
            part.now ≡ specs.slice.between slice.now start (range.end + 1)
    };

    #[inline]
    fn get(self, slice: &'a [T]) -> Option<&'a [T]> {
        if self.end >= slice.len() || self.start > self.end + 1 {
            return None;
        }
        let end = after(self.end, slice.len());
        Some(between(slice, if self.is_exhausted { end } else { self.start }, end))
    }

    #[inline]
    fn index(self, slice: &'a [T]) -> &'a [T] {
        let end = after(self.end, slice.len());
        between(slice, if self.is_exhausted { end } else { self.start }, end)
    }
}

impl<'a, T> SliceIndex<&'a [T]> for RangeFull {
    type Output = &'a [T];

    ghost fits = { λ _ _. ⊤ };
    ghost picks = { λ _ slice part. part ≡ slice };

    #[inline]
    fn get(self, slice: &'a [T]) -> Option<&'a [T]> {
        Some(slice)
    }

    #[inline]
    fn index(self, slice: &'a [T]) -> &'a [T] {
        slice
    }
}

#[inline]
fn between<T>(slice: &[T], start: usize, end: usize) -> &[T]
    requires { specs.slice.IsRange slice.now start end }
    ensures { result.now ≡ specs.slice.between slice.now start end }
{
    slice.split_at(end).0.split_at(start).1
}

// ---- Unique slices

impl<'a, T> SliceIndex<&'a mut [T]> for usize {
    type Output = &'a mut T;

    ghost fits = { λ index slice. index < length slice.old };
    ghost picks = { λ index slice element. specs.slice.LendsAt slice index element };
    ghost is_kept = { specs.slice.IsKept };

    #[inline]
    fn get(self, slice: &'a mut [T]) -> Option<&'a mut T> {
        if self >= slice.len() {
            return None;
        }
        Some(MutSlice::index_mut(slice, self))
    }

    #[inline]
    fn index(self, slice: &'a mut [T]) -> &'a mut T {
        MutSlice::index_mut(slice, self)
    }
}

impl<'a, T> SliceIndex<&'a mut [T]> for Range<usize> {
    type Output = &'a mut [T];

    ghost fits = { λ range slice. specs.slice.IsRange slice.old range.start range.end };
    ghost picks = { λ range slice part. specs.slice.LendsBetween slice range.start range.end part };
    ghost is_kept = { specs.slice.IsKept };

    #[inline]
    fn get(self, slice: &'a mut [T]) -> Option<&'a mut [T]> {
        if self.start > self.end || self.end > slice.len() {
            return None;
        }
        Some(between_mut(slice, self.start, self.end))
    }

    #[inline]
    fn index(self, slice: &'a mut [T]) -> &'a mut [T] {
        between_mut(slice, self.start, self.end)
    }
}

impl<'a, T> SliceIndex<&'a mut [T]> for RangeFrom<usize> {
    type Output = &'a mut [T];

    ghost fits = { λ range slice. range.start ≤ length slice.old };
    ghost picks = { λ range slice part. specs.slice.LendsFrom slice range.start part };
    ghost is_kept = { specs.slice.IsKept };

    #[inline]
    fn get(self, slice: &'a mut [T]) -> Option<&'a mut [T]> {
        if self.start > slice.len() {
            return None;
        }
        Some(from_mut(slice, self.start))
    }

    #[inline]
    fn index(self, slice: &'a mut [T]) -> &'a mut [T] {
        from_mut(slice, self.start)
    }
}

impl<'a, T> SliceIndex<&'a mut [T]> for RangeTo<usize> {
    type Output = &'a mut [T];

    ghost fits = { λ range slice. range.end ≤ length slice.old };
    ghost picks = { λ range slice part. specs.slice.LendsTo slice range.end part };
    ghost is_kept = { specs.slice.IsKept };

    #[inline]
    fn get(self, slice: &'a mut [T]) -> Option<&'a mut [T]> {
        if self.end > slice.len() {
            return None;
        }
        Some(to_mut(slice, self.end))
    }

    #[inline]
    fn index(self, slice: &'a mut [T]) -> &'a mut [T] {
        to_mut(slice, self.end)
    }
}

impl<'a, T> SliceIndex<&'a mut [T]> for RangeToInclusive<usize> {
    type Output = &'a mut [T];

    ghost fits = { λ range slice. range.end < length slice.old };
    ghost picks = { λ range slice part. specs.slice.LendsTo slice (range.end + 1) part };
    ghost is_kept = { specs.slice.IsKept };

    #[inline]
    fn get(self, slice: &'a mut [T]) -> Option<&'a mut [T]> {
        if self.end >= slice.len() {
            return None;
        }
        let end = after(self.end, slice.len());
        Some(to_mut(slice, end))
    }

    #[inline]
    fn index(self, slice: &'a mut [T]) -> &'a mut [T] {
        let end = after(self.end, slice.len());
        to_mut(slice, end)
    }
}

impl<'a, T> SliceIndex<&'a mut [T]> for RangeInclusive<usize> {
    type Output = &'a mut [T];

    ghost fits = { λ range slice. specs.slice.IsRange slice.old range.start (range.end + 1) };
    ghost picks = {
        λ range slice part.
            let start = specs.slice.start_through range.start range.end range.is_exhausted in
            specs.slice.LendsBetween slice start (range.end + 1) part
    };
    ghost is_kept = { specs.slice.IsKept };

    #[inline]
    fn get(self, slice: &'a mut [T]) -> Option<&'a mut [T]> {
        if self.end >= slice.len() || self.start > self.end + 1 {
            return None;
        }
        let end = after(self.end, slice.len());
        Some(between_mut(slice, if self.is_exhausted { end } else { self.start }, end))
    }

    #[inline]
    fn index(self, slice: &'a mut [T]) -> &'a mut [T] {
        let end = after(self.end, slice.len());
        between_mut(slice, if self.is_exhausted { end } else { self.start }, end)
    }
}

impl<'a, T> SliceIndex<&'a mut [T]> for RangeFull {
    type Output = &'a mut [T];

    ghost fits = { λ _ _. ⊤ };
    ghost picks = { λ _ slice part. part ≡ slice };
    ghost is_kept = { specs.slice.IsKept };

    #[inline]
    fn get(self, slice: &'a mut [T]) -> Option<&'a mut [T]> {
        Some(slice)
    }

    #[inline]
    fn index(self, slice: &'a mut [T]) -> &'a mut [T] {
        slice
    }
}

#[inline]
fn between_mut<T>(slice: &mut [T], start: usize, end: usize) -> &mut [T]
    requires { specs.slice.IsRange slice.old start end }
    ensures { specs.slice.LendsBetween slice start end result }
{
    from_mut(to_mut(slice, end), start)
}

#[inline]
fn from_mut<T>(slice: &mut [T], start: usize) -> &mut [T]
    requires { start ≤ length slice.old }
    ensures { specs.slice.LendsFrom slice start result }
{
    let (_front, rest) = slice.split_at_mut(start);
    rest
}

#[inline]
fn to_mut<T>(slice: &mut [T], end: usize) -> &mut [T]
    requires { end ≤ length slice.old }
    ensures { specs.slice.LendsTo slice end result }
{
    let (front, _rest) = slice.split_at_mut(end);
    front
}
