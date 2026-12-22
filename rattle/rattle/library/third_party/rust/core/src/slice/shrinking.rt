// Modified by Anthropic, 2026-12-14

//! Taking a part off one end of a slice, which keeps the rest.

use super::{MutSlice, RefSlice, empty_mut};
use crate::mem;
use crate::ops::{RangeFrom, RangeTo, RangeToInclusive};

mod sealed {
    pub trait Sealed {}
}

/// A range that reaches one end of whatever it is in. Only core implements it, since a slice is split where
/// `cut` says.
pub trait OneSidedRange<T>: sealed::Sealed {
    ghost is_front: { Self → Bool };
    /// Where it cuts a slice.
    ghost middle: { Self → ℕ };

    fn cut(self, len: usize) -> Option<(bool, usize)>
        ensures {
            specs.slice.Gets (middle self ≤ len) (λ it. (it.0 ≡ is_front self) × (it.1 ≡ middle self)) result
        };
}

impl sealed::Sealed for RangeTo<usize> {}
impl sealed::Sealed for RangeToInclusive<usize> {}
impl sealed::Sealed for RangeFrom<usize> {}

impl OneSidedRange<usize> for RangeTo<usize> {
    ghost is_front = { λ _. true };
    ghost middle = { λ range. range.end };

    #[inline]
    fn cut(self, len: usize) -> Option<(bool, usize)> {
        if self.end <= len { Some((true, self.end)) } else { None }
    }
}

impl OneSidedRange<usize> for RangeToInclusive<usize> {
    ghost is_front = { λ _. true };
    ghost middle = { λ range. range.end + 1 };

    #[inline]
    fn cut(self, len: usize) -> Option<(bool, usize)> {
        if self.end < len { Some((true, self.end + 1)) } else { None }
    }
}

impl OneSidedRange<usize> for RangeFrom<usize> {
    ghost is_front = { λ _. false };
    ghost middle = { λ range. range.start };

    #[inline]
    fn cut(self, len: usize) -> Option<(bool, usize)> {
        if self.start <= len { Some((false, self.start)) } else { None }
    }
}

impl<'a, T> RefSlice<'a, T> {
    pub fn split_off<R: OneSidedRange<usize>>(&mut self, range: R) -> Option<&'a [T]>
        ensures {
            let middle = R-OneSidedRange.middle range in
            let front = take middle self.old.now in
            let back = drop middle self.old.now in
            specs.slice.GetsOr (middle ≤ length self.old.now)
                (λ part.
                    (part.now ≡ cond (R-OneSidedRange.is_front range) front back)
                    × (self.new.now ≡ cond (R-OneSidedRange.is_front range) back front))
                (self.new ≡ self.old) result
        }
    {
        let (is_front, middle) = range.cut(self.len())?;
        let (front, back) = self.split_at(middle);
        *self = if is_front { back } else { front };
        Some(if is_front { front } else { back })
    }

    pub fn split_off_first(&mut self) -> Option<&'a T>
        ensures {
            specs.slice.GetsOr (0 < length self.old.now) (λ first. self.old.now ≡ first.now ∷ self.new.now)
                (self.new ≡ self.old) result
        }
    {
        let (first, rest) = self.split_first()?;
        *self = rest;
        Some(first)
    }

    pub fn split_off_last(&mut self) -> Option<&'a T>
        ensures {
            specs.slice.GetsOr (0 < length self.old.now) (λ last. self.old.now ≡ self.new.now ++ [ last.now ])
                (self.new ≡ self.old) result
        }
    {
        let (last, rest) = self.split_last()?;
        *self = rest;
        Some(last)
    }
}

impl<'a, T> MutSlice<'a, T> {
    pub fn split_off_mut<R: OneSidedRange<usize>>(&mut self, range: R) -> Option<&'a mut [T]>
        ensures {
            let middle = R-OneSidedRange.middle range in
            specs.slice.GetsOr (middle ≤ length self.old.old)
                (λ part.
                    cond (R-OneSidedRange.is_front range)
                        (specs.slice.LendsHalves self.old middle part self.new)
                        (specs.slice.LendsHalves self.old middle self.new part))
                (self.new ≡ self.old) result
        }
    {
        let (is_front, middle) = range.cut(self.len())?;
        let (front, back) = mem::replace(self, empty_mut()).split_at_mut(middle);
        if is_front {
            *self = back;
            Some(front)
        } else {
            *self = front;
            Some(back)
        }
    }

    pub fn split_off_first_mut(&mut self) -> Option<&'a mut T>
        ensures {
            specs.slice.GetsOr (0 < length self.old.old) (λ first. specs.slice.LendsFirst self.old first self.new)
                (self.new ≡ self.old) result
        }
    {
        if self.len() == 0 {
            return None;
        }
        let (first, rest) = super::patterns::split_first_mut(mem::replace(self, empty_mut()));
        *self = rest;
        Some(first)
    }

    pub fn split_off_last_mut(&mut self) -> Option<&'a mut T>
        ensures {
            specs.slice.GetsOr (0 < length self.old.old) (λ last. specs.slice.LendsLast self.old last self.new)
                (self.new ≡ self.old) result
        }
    {
        if self.len() == 0 {
            return None;
        }
        let (last, rest) = super::patterns::split_last_mut(mem::replace(self, empty_mut()));
        *self = rest;
        Some(last)
    }
}
