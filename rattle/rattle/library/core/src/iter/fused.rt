// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which iterators stay ended.

use crate::iter::{
    Chain, Cloned, Copied, Cycle, Empty, Enumerate, Filter, FilterMap, Flatten, Fuse, Inspect, Map, OnceWith, Peeking,
    Repeat, RepeatN, RepeatWith, Rev, Skip, SkipWhile, Step, Successors, Take, TakeWhile, Zip,
};
use crate::ops::{Range, RangeFrom, RangeInclusive};
use crate::option;

/// Once it has given `None`, it always does. Nothing's safety may rest on that.
pub trait FusedIterator: Iterator {}

impl<T> FusedIterator for Empty<T> {}
impl<T> FusedIterator for option::IntoIter<T> {}
impl<T: Clone> FusedIterator for Repeat<T> {}
impl<T: Clone> FusedIterator for RepeatN<T> {}
impl<T: Step> FusedIterator for Range<T> {}
impl<T: Step> FusedIterator for RangeFrom<T> {}
impl<T: Step> FusedIterator for RangeInclusive<T> {}
impl<T, F: FnOnce() -> T + Unconditional> FusedIterator for OnceWith<F> {}
impl<T, F: FnMut() -> T + Unconditional> FusedIterator for RepeatWith<F> {}
impl<T: Drop, F: FnMut(&T) -> Option<T> + Unconditional> FusedIterator for Successors<T, F> {}

impl<T, I: Iterator<Item = T> + Drop> FusedIterator for Fuse<I> {}
impl<T, I: Iterator<Item = T> + Clone + Drop> FusedIterator for Cycle<I> {}

impl<T, I: Iterator<Item = T> + FusedIterator> FusedIterator for &mut I {}
impl<T, I: Iterator<Item = T> + FusedIterator> FusedIterator for Enumerate<I> {}
impl<T, I: Iterator<Item = T> + FusedIterator> FusedIterator for Peeking<I, T> {}
impl<T, I: Iterator<Item = T> + FusedIterator> FusedIterator for Take<I> {}
impl<T, I: Iterator<Item = T> + DoubleEndedIterator + FusedIterator> FusedIterator for Rev<I> {}
impl<T: Drop, I: Iterator<Item = T> + FusedIterator> FusedIterator for Skip<I> {}
impl<'a, T: Clone + 'a, I: Iterator<Item = &'a T> + FusedIterator> FusedIterator for Cloned<I> {}
impl<'a, T: Copy + 'a, I: Iterator<Item = &'a T> + FusedIterator> FusedIterator for Copied<I> {}
impl<B, I: Iterator + FusedIterator, F: FnMut(I::Item) -> B + Unconditional> FusedIterator for Map<I, F> {}
impl<T, I: Iterator<Item = T> + FusedIterator, F: FnMut(&T) + Unconditional> FusedIterator for Inspect<I, F> {}

impl<B, I, F> FusedIterator for FilterMap<I, F>
where
    I: Iterator + FusedIterator,
    F: FnMut(I::Item) -> Option<B> + Unconditional,
{
}

macro_rules! with_predicate {
    ($($adapter:ident)*) => {$(
        impl<T: Drop, I, P> FusedIterator for $adapter<I, P>
        where
            I: Iterator<Item = T> + FusedIterator,
            P: FnMut(&T) -> bool + Unconditional,
        {
        }
    )*};
}

with_predicate!(Filter SkipWhile TakeWhile);

impl<T, A, B> FusedIterator for Chain<A, B>
where
    A: Iterator<Item = T> + FusedIterator + Drop,
    B: Iterator<Item = T> + FusedIterator,
{
}

impl<T: Drop, U, A, B> FusedIterator for Zip<A, B>
where
    A: Iterator<Item = T> + FusedIterator,
    B: Iterator<Item = U> + FusedIterator,
{
}

impl<C, T, I, U> FusedIterator for Flatten<I, U>
where
    C: IntoIterator<IntoIter = U, Item = T>,
    I: Iterator<Item = C> + Drop,
    U: Iterator<Item = T> + Drop,
{
}
