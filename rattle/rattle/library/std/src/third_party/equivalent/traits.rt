// Modified by Anthropic, 2026-12-14

//! How the maps and sets of `lang::rust` compare a query with a key.

use crate::lang::rust::borrow::Borrow;
use core::cmp::Ordering;
use core::lang::rust::{LooseEq, LooseHash, LooseOrd};

#[lang = "loose_equivalent"]
pub trait LooseEquivalent<K>: Copy + LooseHash {
    fn equivalent(&self, key: &K) -> bool;
}

#[lang = "loose_comparable"]
pub trait LooseComparable<K>: Copy {
    fn compare(&self, key: &K) -> Ordering;
}

impl<T: LooseHash + LooseEq, K: Borrow<T>> LooseEquivalent<K> for &T {
    #[inline]
    fn equivalent(&self, key: &K) -> bool {
        T::eq(*self, K::borrow(key))
    }
}

impl<T: LooseOrd, K: Borrow<T>> LooseComparable<K> for &T {
    #[inline]
    fn compare(&self, key: &K) -> Ordering {
        T::cmp(*self, K::borrow(key))
    }
}
