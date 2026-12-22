// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Searching a slice. Where several elements match, a binary search returns the index of the last.

use crate::cmp::blocks::{self, LEAST, NEAR};
use crate::cmp::{Ordering, are_equal};
use crate::marker::Unconditional;
use crate::slice::RefSlice;
use crate::third_party::bisection::loops;

impl<'a, T> RefSlice<'a, T> {
    pub fn binary_search(self, item: &T) -> Result<usize, usize>
    where
        T: Ord,
        ensures in_bounds {
            elim result [ Ok index ↦ index < length self.now | Err index ↦ index ≤ length self.now ]
        }
        ensures finds {
            specs.cmp.IsSorted T-Ord.cmp self.now
            → specs.search.Finds (λ x. T-Ord.cmp x item.now) self.now result
        }
    {
        loops::binary_search(self, item)
    }

    pub fn binary_search_by<F>(self, compare: F) -> Result<usize, usize>
    where
        F: FnMut(&'a T) -> Ordering + Unconditional + Drop,
        ensures in_bounds {
            elim result [ Ok index ↦ index < length self.now | Err index ↦ index ≤ length self.now ]
        }
        ensures finds {
            (order : T → specs.cmp.Ordering)
            → specs.search.Computes F-FnMut.post compare order
            → specs.search.IsOrdered order self.now
            → specs.search.Finds order self.now result
        }
    {
        loops::binary_search_by(self, compare)
    }

    pub fn binary_search_by_key<K, F>(self, key: &K, key_of: F) -> Result<usize, usize>
    where
        K: Ord + Drop,
        F: FnMut(&'a T) -> K + Unconditional + Drop,
        ensures in_bounds {
            elim result [ Ok index ↦ index < length self.now | Err index ↦ index ≤ length self.now ]
        }
        ensures finds {
            (part : T → K)
            → specs.search.Computes F-FnMut.post key_of part
            → specs.cmp.IsSorted (λ x y. K-Ord.cmp (part x) (part y)) self.now
            → specs.search.Finds (λ x. K-Ord.cmp (part x) key.now) self.now result
        }
    {
        loops::binary_search_by_key(self, key, key_of)
    }

    pub fn partition_point<P>(self, predicate: P) -> usize
    where
        P: FnMut(&T) -> bool + Unconditional + Drop,
        ensures in_bounds { result ≤ length self.now }
        ensures splits {
            (test : T → Bool)
            → specs.search.Computes P-FnMut.post predicate test
            → specs.search.IsPartitioned test self.now
            → specs.search.SplitsAt test self.now result
        }
    {
        loops::partition_point(self, predicate)
    }

    pub fn is_sorted(self) -> bool
    where
        T: PartialOrd,
        ensures {
            (result ≡ true)
            ↔ specs.search.AllNeighbors (λ x y. specs.cmp.is_le (T-PartialOrd.partial_cmp x y)) self.now (length self.now)
        }
    {
        let len = self.len();
        let (mut index, near) = (1, if len < LEAST { len } else { NEAR });
        while index < near {
            if !T::le(&self[index - 1], &self[index]) {
                return false;
            }
            index += 1;
        }
        near == len || blocks::is_sorted_from(self, near)
    }

    #[inline]
    pub fn contains(self, item: &T) -> bool
    where
        T: PartialEq,
        ensures { (result ≡ true) ↔ specs.search.HasAny (λ x. T-PartialEq.eq x item.now) self.now }
    {
        let len = self.len();
        let (mut index, near) = (0, if len < LEAST { len } else { NEAR });
        while index < near {
            if T::eq(&self[index], item) {
                return true;
            }
            index += 1;
        }
        if near < len {
            return blocks::contains(self.split_at(near).1, item);
        }
        false
    }

    pub fn starts_with(self, needle: &[T]) -> bool
    where
        T: PartialEq,
        ensures fits { result ≡ true → length needle.now ≤ length self.now }
        ensures value { result ≡ specs.search.starts_with T-PartialEq.eq self.now needle.now }
    {
        let len = needle.len();
        if self.len() < len {
            return false;
        }
        let (front, _) = self.split_at(len);
        are_equal(needle, front)
    }

    pub fn ends_with(self, needle: &[T]) -> bool
    where
        T: PartialEq,
        ensures fits { result ≡ true → length needle.now ≤ length self.now }
        ensures value { result ≡ specs.search.ends_with T-PartialEq.eq self.now needle.now }
    {
        let len = self.len();
        let needle_len = needle.len();
        if len < needle_len {
            return false;
        }
        let (_, back) = self.split_at(len - needle_len);
        are_equal(needle, back)
    }
}
