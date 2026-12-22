// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use super::{LooseOrd, LoosePartialEq, LoosePartialOrd};
use crate::cmp::Ordering;
use crate::iter::Peeking;
use crate::marker::Unconditional;

/// `Iterator`'s methods that compare.
pub trait LooseIterator: Iterator {
    #[partial]
    final fn eq<I: IntoIterator>(mut self, other: I) -> bool
    where
        Self: Drop,
        Self::Item: LoosePartialEq<I::Item> + Drop,
        I::Item: Drop,
        I::IntoIter: Drop,
    {
        let mut others = other.into_iter();
        while let Some(left) = self.next() {
            let Some(right) = others.next() else { return false };
            if !LoosePartialEq::eq(&left, &right) {
                return false;
            }
        }
        others.next().is_none()
    }

    #[partial]
    final fn ne<I: IntoIterator>(self, other: I) -> bool
    where
        Self: Drop,
        Self::Item: LoosePartialEq<I::Item> + Drop,
        I::Item: Drop,
        I::IntoIter: Drop,
    {
        !LooseIterator::eq(self, other)
    }

    #[partial]
    final fn cmp<I: IntoIterator<Item = Self::Item>>(mut self, other: I) -> Ordering
    where
        Self: Drop,
        Self::Item: LooseOrd + Drop,
        I::IntoIter: Drop,
    {
        let mut others = other.into_iter();
        while let Some(left) = self.next() {
            let Some(right) = others.next() else { return Ordering::Greater };
            match LooseOrd::cmp(&left, &right) {
                Ordering::Equal => {}
                unequal => return unequal,
            }
        }
        if others.next().is_none() { Ordering::Equal } else { Ordering::Less }
    }

    #[partial]
    final fn partial_cmp<I: IntoIterator>(mut self, other: I) -> Option<Ordering>
    where
        Self: Drop,
        Self::Item: LoosePartialOrd<I::Item> + Drop,
        I::Item: Drop,
        I::IntoIter: Drop,
    {
        let mut others = other.into_iter();
        while let Some(left) = self.next() {
            let Some(right) = others.next() else { return Some(Ordering::Greater) };
            match LoosePartialOrd::partial_cmp(&left, &right) {
                Some(Ordering::Equal) => {}
                unequal => return unequal,
            }
        }
        Some(if others.next().is_none() { Ordering::Equal } else { Ordering::Less })
    }

    #[partial]
    final fn lt<I: IntoIterator>(self, other: I) -> bool
    where
        Self: Drop,
        Self::Item: LoosePartialOrd<I::Item> + Drop,
        I::Item: Drop,
        I::IntoIter: Drop,
    {
        matches!(LooseIterator::partial_cmp(self, other), Some(Ordering::Less))
    }

    #[partial]
    final fn le<I: IntoIterator>(self, other: I) -> bool
    where
        Self: Drop,
        Self::Item: LoosePartialOrd<I::Item> + Drop,
        I::Item: Drop,
        I::IntoIter: Drop,
    {
        matches!(LooseIterator::partial_cmp(self, other), Some(Ordering::Less | Ordering::Equal))
    }

    #[partial]
    final fn gt<I: IntoIterator>(self, other: I) -> bool
    where
        Self: Drop,
        Self::Item: LoosePartialOrd<I::Item> + Drop,
        I::Item: Drop,
        I::IntoIter: Drop,
    {
        matches!(LooseIterator::partial_cmp(self, other), Some(Ordering::Greater))
    }

    #[partial]
    final fn ge<I: IntoIterator>(self, other: I) -> bool
    where
        Self: Drop,
        Self::Item: LoosePartialOrd<I::Item> + Drop,
        I::Item: Drop,
        I::IntoIter: Drop,
    {
        matches!(LooseIterator::partial_cmp(self, other), Some(Ordering::Greater | Ordering::Equal))
    }

    #[partial]
    final fn is_sorted(mut self) -> bool
    where
        Self: Drop,
        Self::Item: LoosePartialOrd + Drop,
    {
        let Some(mut last) = self.next() else { return true };
        while let Some(item) = self.next() {
            if !LoosePartialOrd::le(&last, &item) {
                return false;
            }
            last = item;
        }
        true
    }

    #[partial]
    final fn is_sorted_by_key<K, F>(mut self, mut key_of: F) -> bool
    where
        Self: Drop,
        K: LoosePartialOrd + Drop,
        F: FnMut(Self::Item) -> K + Unconditional + Drop,
    {
        let Some(first) = self.next() else { return true };
        let mut last = key_of(first);
        while let Some(item) = self.next() {
            let key = key_of(item);
            if !LoosePartialOrd::le(&last, &key) {
                return false;
            }
            last = key;
        }
        true
    }

    #[partial]
    final fn min(mut self) -> Option<Self::Item>
    where
        Self: Drop,
        Self::Item: LooseOrd + Drop,
    {
        let mut least = self.next()?;
        while let Some(item) = self.next() {
            if let Ordering::Greater = LooseOrd::cmp(&least, &item) {
                least = item;
            }
        }
        Some(least)
    }

    #[partial]
    final fn max(mut self) -> Option<Self::Item>
    where
        Self: Drop,
        Self::Item: LooseOrd + Drop,
    {
        let mut greatest = self.next()?;
        while let Some(item) = self.next() {
            if let Ordering::Less | Ordering::Equal = LooseOrd::cmp(&greatest, &item) {
                greatest = item;
            }
        }
        Some(greatest)
    }

    #[partial]
    final fn min_by_key<K, F>(self, key_of: F) -> Option<Self::Item>
    where
        Self: Drop,
        Self::Item: Drop,
        K: LooseOrd + Drop,
        F: FnMut(&Self::Item) -> K + Unconditional + Drop,
    {
        let (_, least) = extreme_by_key(self, key_of, true)?;
        Some(least)
    }

    #[partial]
    final fn max_by_key<K, F>(self, key_of: F) -> Option<Self::Item>
    where
        Self: Drop,
        Self::Item: Drop,
        K: LooseOrd + Drop,
        F: FnMut(&Self::Item) -> K + Unconditional + Drop,
    {
        let (_, greatest) = extreme_by_key(self, key_of, false)?;
        Some(greatest)
    }
}

impl<I: Iterator> LooseIterator for I {}

#[partial]
fn extreme_by_key<T, K, I, F>(mut iter: I, mut key_of: F, wants_least: bool) -> Option<(K, T)>
where
    T: Drop,
    K: LooseOrd + Drop,
    I: Iterator<Item = T> + Drop,
    F: FnMut(&T) -> K + Unconditional + Drop,
{
    let first = iter.next()?;
    let mut best = (key_of(&first), first);
    while let Some(item) = iter.next() {
        let next = (key_of(&item), item);
        if K::cmp(&best.0, &next.0).is_gt() == wants_least {
            best = next;
        }
    }
    Some(best)
}

impl<T: Drop, I: Iterator<Item = T>> Peeking<I, T> {
    pub fn next_if_eq(&mut self, expected: &T) -> Option<T>
    where
        T: LoosePartialEq,
    {
        if T::eq(self.peek()?, expected) { Self::next(self) } else { None }
    }
}
