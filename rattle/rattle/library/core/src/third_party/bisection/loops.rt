// Modified by Anthropic, 2026-12-14

//! The bodies of a slice's binary searches.
//!
//! Each search has its own loop, since going through `binary_search_by` can make it much slower at O3.

use crate::cmp::Ordering;
use crate::marker::Unconditional;

#[inline(always)]
pub(crate) fn binary_search<T>(items: &[T], item: &T) -> Result<usize, usize>
where
    T: Ord,
    ensures in_bounds {
        elim result [ Ok index ↦ index < length items.now | Err index ↦ index ≤ length items.now ]
    }
    ensures finds {
        specs.cmp.IsSorted T-Ord.cmp items.now
        → specs.search.Finds (λ x. T-Ord.cmp x item.now) items.now result
    }
{
    let mut size = items.len();
    if size == 0 {
        return Err(0);
    }
    let mut base = 0;
    while size > 1 {
        let half = size / 2;
        let middle = base + half;
        match T::cmp(&items[middle], item) {
            Ordering::Greater => {}
            _ => base = middle,
        }
        size -= half;
    }
    match T::cmp(&items[base], item) {
        Ordering::Equal => Ok(base),
        Ordering::Less => Err(base + 1),
        Ordering::Greater => Err(base),
    }
}

#[inline(always)]
pub(crate) fn binary_search_by<'a, T, F>(items: &'a [T], mut compare: F) -> Result<usize, usize>
where
    F: FnMut(&'a T) -> Ordering + Unconditional + Drop,
    ensures in_bounds {
        elim result [ Ok index ↦ index < length items.now | Err index ↦ index ≤ length items.now ]
    }
    ensures finds {
        (order : T → specs.cmp.Ordering)
        → specs.search.Computes F-FnMut.post compare order
        → specs.search.IsOrdered order items.now
        → specs.search.Finds order items.now result
    }
{
    let mut size = items.len();
    if size == 0 {
        return Err(0);
    }
    let mut base = 0;
    while size > 1 {
        let half = size / 2;
        let middle = base + half;
        match compare(&items[middle]) {
            Ordering::Greater => {}
            _ => base = middle,
        }
        size -= half;
    }
    match compare(&items[base]) {
        Ordering::Equal => Ok(base),
        Ordering::Less => Err(base + 1),
        Ordering::Greater => Err(base),
    }
}

#[inline(always)]
pub(crate) fn binary_search_by_key<'a, T, K, F>(
    items: &'a [T],
    key: &K,
    mut key_of: F,
) -> Result<usize, usize>
where
    K: Ord + Drop,
    F: FnMut(&'a T) -> K + Unconditional + Drop,
    ensures in_bounds {
        elim result [ Ok index ↦ index < length items.now | Err index ↦ index ≤ length items.now ]
    }
    ensures finds {
        (part : T → K)
        → specs.search.Computes F-FnMut.post key_of part
        → specs.cmp.IsSorted (λ x y. K-Ord.cmp (part x) (part y)) items.now
        → specs.search.Finds (λ x. K-Ord.cmp (part x) key.now) items.now result
    }
{
    let mut size = items.len();
    if size == 0 {
        return Err(0);
    }
    let mut base = 0;
    while size > 1 {
        let half = size / 2;
        let middle = base + half;
        let found = key_of(&items[middle]);
        match K::cmp(&found, key) {
            Ordering::Greater => {}
            _ => base = middle,
        }
        size -= half;
    }
    let found = key_of(&items[base]);
    match K::cmp(&found, key) {
        Ordering::Equal => Ok(base),
        Ordering::Less => Err(base + 1),
        Ordering::Greater => Err(base),
    }
}

#[inline(always)]
pub(crate) fn partition_point<T, P>(items: &[T], mut predicate: P) -> usize
where
    P: FnMut(&T) -> bool + Unconditional + Drop,
    ensures in_bounds { result ≤ length items.now }
    ensures splits {
        (test : T → Bool)
        → specs.search.Computes P-FnMut.post predicate test
        → specs.search.IsPartitioned test items.now
        → specs.search.SplitsAt test items.now result
    }
{
    let mut size = items.len();
    if size == 0 {
        return 0;
    }
    let mut base = 0;
    while size > 1 {
        let half = size / 2;
        let middle = base + half;
        if predicate(&items[middle]) {
            base = middle;
        }
        size -= half;
    }
    if predicate(&items[base]) { base + 1 } else { base }
}
