// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finding an ordered map's key by a reference that it borrows as.

ghost { from Rattle.core.specs.Traits.Cmp use Ordering };

use core::cmp::Ordering;
use crate::borrow::{Borrow, CowSlice, CowStr, Reference};
use crate::boxed::{Box, BoxStr};
use crate::path::{ArcPath, BoxPath, CowPath, PathBuf, RcPath, RefPath};
use crate::rc::{Rc, RcStr};
use crate::string::String;
use crate::sync::{Arc, ArcStr};
use crate::vec::Vec;

/// A reference whose `cmp` works across lifetimes.
pub trait OrdQuery: Reference + Ord {
    fn cmp_at<'a>(self, other: Self::At<'a>) -> Ordering
    where
        Self: 'a,
        ensures { result ≡ Self-Ord.cmp self (Self-At-Like.longer other) };
}

/// A key that is ordered as its borrow is.
pub trait OrdKey<R: OrdQuery>: Borrow<R> + Ord {
    ghost keeps_cmp: {
        (x y : Self) → R-Ord.cmp (Self-Borrow.borrowed x) (Self-Borrow.borrowed y) ≡ Self-Ord.cmp x y
    };
}

#[inline]
pub(crate) fn against<K: OrdKey<Q>, Q: OrdQuery>(query: Q, key: &K) -> Ordering
    ensures { result ≡ specs.against Q-Ord.cmp K-Borrow.borrowed query key.now }
{
    query.cmp_at(<K as Borrow<Q>>::borrow(key))
}

// ---- What a search is given. A closure's type would name the map's values, so maps couldn't share their searches.

/// It says how it compares with each stored key.
pub(crate) trait Sought<level l, K>: Copy logic l {
    ghost gives: { Self → specs.RefValue K → Ordering → Type l } = { λ _ _ _. Unit {l} };

    fn against(self, key: &K) -> Ordering
        ensures { gives self key result };
}

/// An order of keys, for a function that owns those that it compares.
pub(crate) trait Order<level l, K>: Copy logic l {
    ghost gives: { specs.RefValue K × specs.RefValue K → Ordering → Type l } = { λ _ _. Unit {l} };

    fn compare(self, one: &K, other: &K) -> Ordering
        ensures { gives (one, other) result };
}

impl<K, F: Fn(&K) -> Ordering + Unconditional> Sought<K> for &F {
    ghost gives = { λ it. F-Fn.post it.now };

    #[inline(always)]
    fn against(self, key: &K) -> Ordering {
        self(key)
    }
}

#[derive(Clone, Copy)]
pub(crate) struct Query<Q>(pub(crate) Q);

impl<K: OrdKey<Q>, Q: OrdQuery> Sought<K> for Query<Q> {
    ghost gives = { λ it key answer. Lift (answer ≡ specs.against Q-Ord.cmp K-Borrow.borrowed it.field-0 key.now) };

    #[inline(always)]
    fn against(self, key: &K) -> Ordering {
        against(self.0, key)
    }
}

#[derive(Clone, Copy)]
pub(crate) struct Key<R, O>(pub(crate) R, pub(crate) O);

impl<K, O: Order<K>> Sought<K> for Key<&K, O> {
    ghost gives = { λ it key. O-Order.gives (it.field-0, key) };

    #[inline(always)]
    fn against(self, key: &K) -> Ordering {
        self.1.compare(self.0, key)
    }
}

#[derive(Clone, Copy)]
pub(crate) struct ByOrd;

impl<K: Ord> Order<K> for ByOrd {
    ghost gives = { λ keys answer. Lift (answer ≡ K-Ord.cmp keys.0.now keys.1.now) };

    #[inline(always)]
    fn compare(self, one: &K, other: &K) -> Ordering {
        K::cmp(one, other)
    }
}

// ---- A plain reference

impl<'q, T: Ord> OrdQuery for &'q T {
    #[inline]
    fn cmp_at<'a>(self, other: &'a T) -> Ordering
    where
        Self: 'a,
    {
        T::cmp(self, other)
    }
}

impl<'q, T: Ord> OrdKey<&'q T> for T {}

impl<'q, T: Ord> OrdKey<&'q T> for &T {}

impl<'q, T: Ord> OrdKey<&'q T> for &mut T {}

impl<'q, T: Ord> OrdKey<&'q T> for Arc<T> {}

impl<'q, T: Ord> OrdKey<&'q T> for Box<T> {}

impl<'q, T: Ord> OrdKey<&'q T> for Rc<T> {}

// ---- Text

impl<'q> OrdQuery for &'q str {
    #[inline]
    fn cmp_at<'a>(self, other: &'a str) -> Ordering
    where
        Self: 'a,
    {
        let query: &'a str = self;
        Ord::cmp(&query, &other)
    }
}

impl<'q> OrdKey<&'q str> for &str {}

impl<'q> OrdKey<&'q str> for String {}

impl<'q> OrdKey<&'q str> for BoxStr {}

impl<'q> OrdKey<&'q str> for ArcStr {}

impl<'q> OrdKey<&'q str> for RcStr {}

impl<'q> OrdKey<&'q str> for CowStr<'_> {}

// ---- Slices

impl<'q, T: Ord> OrdQuery for &'q [T] {
    #[inline]
    fn cmp_at<'a>(self, other: &'a [T]) -> Ordering
    where
        Self: 'a,
    {
        let query: &'a [T] = self;
        Ord::cmp(&query, &other)
    }
}

impl<'q, T: Ord> OrdKey<&'q [T]> for &[T] {}

impl<'q, T: Ord, const N: usize> OrdKey<&'q [T]> for [T; N] {}

impl<'q, T: Ord> OrdKey<&'q [T]> for Vec<T> {}

impl<'q, T: Clone + Ord> OrdKey<&'q [T]> for CowSlice<'_, T> {}

// ---- Paths

impl<'q> OrdQuery for RefPath<'q> {
    #[inline]
    fn cmp_at<'a>(self, other: RefPath<'a>) -> Ordering
    where
        Self: 'a,
    {
        let query: RefPath<'a> = self;
        Ord::cmp(&query, &other)
    }
}

impl<'q> OrdKey<RefPath<'q>> for RefPath<'_> {}

impl<'q> OrdKey<RefPath<'q>> for PathBuf {}

impl<'q> OrdKey<RefPath<'q>> for BoxPath {}

impl<'q> OrdKey<RefPath<'q>> for CowPath<'_> {}

impl<'q> OrdKey<RefPath<'q>> for ArcPath {}

impl<'q> OrdKey<RefPath<'q>> for RcPath {}
