// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finding a hash map's key by a reference that it borrows as.

use core::hash::Hash;
use crate::borrow::{Borrow, CowSlice, CowStr, Reference};
use crate::boxed::{Box, BoxStr};
use crate::path::{ArcPath, BoxPath, CowPath, PathBuf, RcPath, RefPath};
use crate::rc::{Rc, RcStr};
use crate::string::String;
use crate::sync::{Arc, ArcStr};
use crate::vec::Vec;

/// A reference whose `==` works across lifetimes.
pub trait HashQuery: Reference + Hash {
    fn eq_at<'a>(self, other: Self::At<'a>) -> bool
    where
        Self: 'a,
        ensures { result ≡ Self-PartialEq.eq self (Self-At-Like.longer other) };
}

/// A key that compares and hashes as its borrow does.
pub trait HashKey<R: HashQuery>: Borrow<R> + Hash {
    ghost keeps_eq: {
        (x y : Self) → R-PartialEq.eq (Self-Borrow.borrowed x) (Self-Borrow.borrowed y) ≡ Self-PartialEq.eq x y
    };
    ghost keeps_hash: {
        (x : Self) (state : specs.hash.State)
        → R-Hash.hash (Self-Borrow.borrowed x) state ≡ Self-Hash.hash x state
    };
}

#[inline]
pub(crate) fn is_match<K: HashKey<Q>, Q: HashQuery>(query: Q, key: &K) -> bool
    ensures { result ≡ specs.against Q-PartialEq.eq K-Borrow.borrowed query key.now }
{
    query.eq_at(<K as Borrow<Q>>::borrow(key))
}

// ---- A plain reference

impl<'q, T: Hash> HashQuery for &'q T {
    #[inline]
    fn eq_at<'a>(self, other: &'a T) -> bool
    where
        Self: 'a,
    {
        T::eq(self, other)
    }
}

impl<'q, T: Hash + Eq> HashKey<&'q T> for T {}

impl<'q, T: Hash + Eq> HashKey<&'q T> for &T {}

impl<'q, T: Hash + Eq> HashKey<&'q T> for &mut T {}

impl<'q, T: Hash + Eq> HashKey<&'q T> for Arc<T> {}

impl<'q, T: Hash + Eq> HashKey<&'q T> for Box<T> {}

impl<'q, T: Hash + Eq> HashKey<&'q T> for Rc<T> {}

// ---- Text

impl<'q> HashQuery for &'q str {
    #[inline]
    fn eq_at<'a>(self, other: &'a str) -> bool
    where
        Self: 'a,
    {
        let query: &'a str = self;
        PartialEq::eq(&query, &other)
    }
}

impl<'q> HashKey<&'q str> for &str {}

impl<'q> HashKey<&'q str> for String {}

impl<'q> HashKey<&'q str> for BoxStr {}

impl<'q> HashKey<&'q str> for ArcStr {}

impl<'q> HashKey<&'q str> for RcStr {}

impl<'q> HashKey<&'q str> for CowStr<'_> {}

// ---- Slices

impl<'q, T: Hash> HashQuery for &'q [T] {
    #[inline]
    fn eq_at<'a>(self, other: &'a [T]) -> bool
    where
        Self: 'a,
    {
        let query: &'a [T] = self;
        PartialEq::eq(&query, &other)
    }
}

impl<'q, T: Hash + Eq> HashKey<&'q [T]> for &[T] {}

impl<'q, T: Hash + Eq, const N: usize> HashKey<&'q [T]> for [T; N] {}

impl<'q, T: Hash + Eq> HashKey<&'q [T]> for Vec<T> {}

impl<'q, T: Clone + Hash + Eq> HashKey<&'q [T]> for CowSlice<'_, T> {}

// ---- Paths

impl<'q> HashQuery for RefPath<'q> {
    #[inline]
    fn eq_at<'a>(self, other: RefPath<'a>) -> bool
    where
        Self: 'a,
    {
        let query: RefPath<'a> = self;
        PartialEq::eq(&query, &other)
    }
}

impl<'q> HashKey<RefPath<'q>> for RefPath<'_> {}

impl<'q> HashKey<RefPath<'q>> for PathBuf {}

impl<'q> HashKey<RefPath<'q>> for BoxPath {}

impl<'q> HashKey<RefPath<'q>> for CowPath<'_> {}

impl<'q> HashKey<RefPath<'q>> for ArcPath {}

impl<'q> HashKey<RefPath<'q>> for RcPath {}
