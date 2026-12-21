// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The types behind `..` and `..=`.

use crate::lang::rust;

/// `start..end`
#[lang = "range"]
#[derive(Clone, Drop, PartialEq, Eq, Hash)]
#[derive(rust::LoosePartialEq, rust::LooseEq, rust::LooseHash)]
pub struct Range<T> {
    pub start: T,
    pub end: T,
}

impl<T: Default> Default for Range<T> {
    ghost is_default = { λ it. T-Default.is_default it.start × T-Default.is_default it.end };

    fn default() -> Self {
        Range { start: T::default(), end: T::default() }
    }
}

impl<T: PartialOrd> Range<T> {
    pub fn contains(&self, item: &T) -> bool
        ensures {
            let cmp = T-PartialOrd.partial_cmp in
            result ≡ (specs.cmp.is_le (cmp self.now.start item.now) && specs.cmp.is_lt (cmp item.now self.now.end))
        }
    {
        self.start <= *item && *item < self.end
    }

    pub fn is_empty(&self) -> bool
        ensures { result ≡ not (specs.cmp.is_lt (T-PartialOrd.partial_cmp self.now.start self.now.end)) }
    {
        !(self.start < self.end)
    }
}

/// `start..=end`
#[lang = "range_inclusive"]
#[derive(Clone, Drop, PartialEq, Eq, Hash)]
#[derive(rust::LoosePartialEq, rust::LooseEq, rust::LooseHash)]
pub struct RangeInclusive<T> {
    pub(crate) start: T,
    pub(crate) end: T,
    /// Whether iteration has yielded every value.
    pub(crate) is_exhausted: bool,
}

impl<T> RangeInclusive<T> {
    #[lang = "range_inclusive_new"]
    pub const fn new(start: T, end: T) -> RangeInclusive<T>
        ensures { (result.start ≡ start) × (result.end ≡ end) × (result.is_exhausted ≡ false) }
    {
        RangeInclusive { start, end, is_exhausted: false }
    }

    pub const fn start(&self) -> &T
        ensures { result.now ≡ self.now.start }
    {
        &self.start
    }

    pub const fn end(&self) -> &T
        ensures { result.now ≡ self.now.end }
    {
        &self.end
    }

    pub fn into_inner(self) -> (T, T)
        ensures { result ≡ (self.start, self.end) }
    {
        let RangeInclusive { start, end, is_exhausted: _ } = self;
        (start, end)
    }
}

impl<T: PartialOrd> RangeInclusive<T> {
    pub fn contains(&self, item: &T) -> bool
        ensures {
            let cmp = T-PartialOrd.partial_cmp in
            result ≡ (not self.now.is_exhausted
                && specs.cmp.is_le (cmp self.now.start item.now) && specs.cmp.is_le (cmp item.now self.now.end))
        }
    {
        !self.is_exhausted && self.start <= *item && *item <= self.end
    }

    pub fn is_empty(&self) -> bool
        ensures {
            result ≡ (self.now.is_exhausted
                || not (specs.cmp.is_le (T-PartialOrd.partial_cmp self.now.start self.now.end)))
        }
    {
        self.is_exhausted || !(self.start <= self.end)
    }
}

/// `start..`
#[lang = "range_from"]
#[derive(Clone, Drop, PartialEq, Eq, Hash)]
#[derive(rust::LoosePartialEq, rust::LooseEq, rust::LooseHash)]
pub struct RangeFrom<T> {
    pub start: T,
}

impl<T: PartialOrd> RangeFrom<T> {
    pub fn contains(&self, item: &T) -> bool
        ensures { result ≡ specs.cmp.is_le (T-PartialOrd.partial_cmp self.now.start item.now) }
    {
        self.start <= *item
    }
}

/// `..end`
#[lang = "range_to"]
#[derive(Clone, Copy, Drop, PartialEq, Eq, Hash)]
#[derive(rust::LoosePartialEq, rust::LooseEq, rust::LooseHash)]
pub struct RangeTo<T> {
    pub end: T,
}

impl<T: PartialOrd> RangeTo<T> {
    pub fn contains(&self, item: &T) -> bool
        ensures { result ≡ specs.cmp.is_lt (T-PartialOrd.partial_cmp item.now self.now.end) }
    {
        *item < self.end
    }
}

/// `..=end`
#[lang = "range_to_inclusive"]
#[derive(Clone, Copy, Drop, PartialEq, Eq, Hash)]
#[derive(rust::LoosePartialEq, rust::LooseEq, rust::LooseHash)]
pub struct RangeToInclusive<T> {
    pub end: T,
}

impl<T: PartialOrd> RangeToInclusive<T> {
    pub fn contains(&self, item: &T) -> bool
        ensures { result ≡ specs.cmp.is_le (T-PartialOrd.partial_cmp item.now self.now.end) }
    {
        *item <= self.end
    }
}

/// `..`
#[lang = "range_full"]
#[derive(Clone, Copy, Default, PartialEq, Eq, Hash)]
pub struct RangeFull;
