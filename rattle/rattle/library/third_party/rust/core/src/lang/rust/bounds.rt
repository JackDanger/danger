// Modified by Anthropic, 2026-12-14

use super::LoosePartialOrd;
use crate::ops::Bound::{Excluded, Included, Unbounded};
use crate::ops::RangeBounds;

/// `RangeBounds`' method that compares.
pub trait LooseRangeBounds<T>: RangeBounds<T> {
    final fn contains(&self, item: &T) -> bool
    where
        T: LoosePartialOrd,
    {
        let has_started = match self.start_bound() {
            Included(start) => T::le(start, item),
            Excluded(start) => T::lt(start, item),
            Unbounded => true,
        };
        has_started && match self.end_bound() {
            Included(end) => T::le(item, end),
            Excluded(end) => T::lt(item, end),
            Unbounded => true,
        }
    }
}

impl<T, R: RangeBounds<T>> LooseRangeBounds<T> for R {}
