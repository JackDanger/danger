// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `&text[range]` and `text.get(range)`.

use super::RefStr;
use crate::ops::{Range, RangeFrom, RangeFull, RangeInclusive, RangeTo, RangeToInclusive};
use crate::slice::SliceIndex;
use crate::slice::index::after;

impl<'a> RefStr<'a> {
    pub fn get<I: SliceIndex<&'a str>>(self, range: I) -> Option<I::Output>
        ensures { specs.slice.Gets (I-SliceIndex.fits range self) (I-SliceIndex.picks range self) result }
    {
        range.get(self)
    }

    #[inline]
    fn has_range(self, start: usize, end: usize) -> bool
        ensures { result ≡ true ↔ specs.str.IsRange self.now start end }
    {
        start <= end && self.is_char_boundary(start) && self.is_char_boundary(end)
    }

    #[inline]
    fn between(self, start: usize, end: usize) -> &'a str
        requires { specs.str.IsRange self.now start end }
        ensures { result.now ≡ specs.str.between self.now start end }
    {
        self.cut_at(end).0.cut_at(start).1
    }

    #[inline]
    fn through(self, range: RangeInclusive<usize>) -> &'a str
        requires { specs.str.IsRange self.now range.start (range.end + 1) }
        ensures {
            let end = range.end + 1 in
            result.now ≡ specs.str.between self.now (cond range.is_exhausted end range.start) end
        }
    {
        let end = after(range.end, self.len());
        self.between(if range.is_exhausted { end } else { range.start }, end)
    }
}

impl<'a> SliceIndex<&'a str> for Range<usize> {
    type Output = &'a str;

    ghost fits = { λ range text. specs.str.IsRange text.now range.start range.end };
    ghost picks = { λ range text part. part.now ≡ specs.str.between text.now range.start range.end };

    #[inline]
    fn get(self, text: &'a str) -> Option<&'a str> {
        if text.has_range(self.start, self.end) { Some(text.between(self.start, self.end)) } else { None }
    }

    #[inline]
    fn index(self, text: &'a str) -> &'a str {
        text.between(self.start, self.end)
    }
}

impl<'a> SliceIndex<&'a str> for RangeFrom<usize> {
    type Output = &'a str;

    ghost fits = { λ range text. specs.str.IsBoundary text.now range.start };
    ghost picks = { λ range text part. part.now ≡ drop range.start text.now };

    #[inline]
    fn get(self, text: &'a str) -> Option<&'a str> {
        if text.is_char_boundary(self.start) { Some(text.cut_at(self.start).1) } else { None }
    }

    #[inline]
    fn index(self, text: &'a str) -> &'a str {
        text.cut_at(self.start).1
    }
}

impl<'a> SliceIndex<&'a str> for RangeTo<usize> {
    type Output = &'a str;

    ghost fits = { λ range text. specs.str.IsBoundary text.now range.end };
    ghost picks = { λ range text part. part.now ≡ take range.end text.now };

    #[inline]
    fn get(self, text: &'a str) -> Option<&'a str> {
        if text.is_char_boundary(self.end) { Some(text.cut_at(self.end).0) } else { None }
    }

    #[inline]
    fn index(self, text: &'a str) -> &'a str {
        text.cut_at(self.end).0
    }
}

impl<'a> SliceIndex<&'a str> for RangeInclusive<usize> {
    type Output = &'a str;

    ghost fits = { λ range text. specs.str.IsRange text.now range.start (range.end + 1) };
    ghost picks = {
        λ range text part.
            let end = range.end + 1 in
            part.now ≡ specs.str.between text.now (cond range.is_exhausted end range.start) end
    };

    #[inline]
    fn get(self, text: &'a str) -> Option<&'a str> {
        let fits = self.end < text.len() && text.has_range(self.start, self.end + 1);
        if fits { Some(text.through(self)) } else { None }
    }

    #[inline]
    fn index(self, text: &'a str) -> &'a str {
        text.through(self)
    }
}

impl<'a> SliceIndex<&'a str> for RangeToInclusive<usize> {
    type Output = &'a str;

    ghost fits = { λ range text. specs.str.IsBoundary text.now (range.end + 1) };
    ghost picks = { λ range text part. part.now ≡ take (range.end + 1) text.now };

    #[inline]
    fn get(self, text: &'a str) -> Option<&'a str> {
        let fits = self.end < text.len() && text.is_char_boundary(self.end + 1);
        if fits { Some(text.cut_at(self.end + 1).0) } else { None }
    }

    #[inline]
    fn index(self, text: &'a str) -> &'a str {
        text.cut_at(after(self.end, text.len())).0
    }
}

impl<'a> SliceIndex<&'a str> for RangeFull {
    type Output = &'a str;

    ghost fits = { λ _ _. ⊤ };
    ghost picks = { λ _ text part. part ≡ text };

    #[inline]
    fn get(self, text: &'a str) -> Option<&'a str> {
        Some(text)
    }

    #[inline]
    fn index(self, text: &'a str) -> &'a str {
        text
    }
}
