// Modified by Anthropic, 2026-12-14

//! What the maps and sets look a key up by: a reference to anything that the key borrows as. If that is
//! only itself, the compiler coerces the query to a `&K`.

use crate::borrow::{CowSlice, CowStr};
use crate::boxed::{Box, BoxSlice, BoxStr};
use crate::collections::hash_key::is_match;
use crate::collections::ord_key::{Order, Sought, against};
use crate::ffi::{CString, OsString, RefCStr, RefOsStr};
use crate::lang::rust::borrow::{BorrowSlice, BorrowStr};
use crate::path::{ArcPath, BoxPath, CowPath, PathBuf, RcPath, RefPath};
use crate::rc::{Rc, RcSlice, RcStr};
use crate::string::String;
use crate::sync::{Arc, ArcSlice, ArcStr};
use crate::vec::Vec;
use core::cmp::Ordering;
use core::lang::rust::{LooseEq, LooseHash, LooseOrd, LoosePartialEq};
pub use crate::third_party::equivalent::traits::{LooseComparable, LooseEquivalent};

impl<T: LooseHash + LooseEq, K: BorrowSlice<T>> LooseEquivalent<K> for &[T] {
    #[inline]
    fn equivalent(&self, key: &K) -> bool {
        LoosePartialEq::eq(self, &K::borrow(key))
    }
}

impl<T: LooseOrd, K: BorrowSlice<T>> LooseComparable<K> for &[T] {
    #[inline]
    fn compare(&self, key: &K) -> Ordering {
        LooseOrd::cmp(self, &K::borrow(key))
    }
}

impl<K: BorrowStr> LooseEquivalent<K> for &str {
    #[inline]
    fn equivalent(&self, key: &K) -> bool {
        *self == K::borrow(key)
    }
}

impl<K: BorrowStr> LooseComparable<K> for &str {
    #[inline]
    fn compare(&self, key: &K) -> Ordering {
        Ord::cmp(self, &K::borrow(key))
    }
}

macro_rules! as_the_lawful {
    ($($query:ty => $key:ty),*) => {$(
        impl<'a> LooseEquivalent<$key> for $query {
            fn equivalent(&self, key: &$key) -> bool {
                is_match(*self, key)
            }
        }

        impl<'a> LooseComparable<$key> for $query {
            fn compare(&self, key: &$key) -> Ordering {
                against(*self, key)
            }
        }
    )*};
}

as_the_lawful!(RefPath<'_> => PathBuf, RefPath<'_> => BoxPath, RefPath<'_> => ArcPath, RefPath<'_> => RcPath);
as_the_lawful!(RefPath<'_> => CowPath<'a>, RefPath<'_> => RefPath<'a>);

macro_rules! as_lent {
    ($($query:ty => $key:ty, |$it:ident| $lent:expr);*) => {$(
        impl<'a> LooseEquivalent<$key> for $query {
            fn equivalent(&self, $it: &$key) -> bool {
                *self == $lent
            }
        }

        impl<'a> LooseComparable<$key> for $query {
            fn compare(&self, $it: &$key) -> Ordering {
                Ord::cmp(self, &$lent)
            }
        }
    )*};
}

as_lent! {
    RefOsStr<'_> => OsString, |key| key.as_os_str();
    RefOsStr<'_> => RefOsStr<'a>, |key| *key;
    RefCStr<'_> => CString, |key| key.as_c_str();
    RefCStr<'_> => RefCStr<'a>, |key| *key
}

// ---- What a tree's search is given

#[derive(Clone, Copy)]
pub(super) struct LooseQuery<Q>(pub(super) Q);

impl<K, Q: LooseComparable<K>> Sought<K> for LooseQuery<Q> {
    #[inline(always)]
    fn against(self, key: &K) -> Ordering {
        self.0.compare(key)
    }
}

#[derive(Clone, Copy)]
pub(super) struct ByLooseOrd;

impl<K: LooseOrd> Order<K> for ByLooseOrd {
    #[inline(always)]
    fn compare(self, one: &K, other: &K) -> Ordering {
        LooseOrd::cmp(one, other)
    }
}

// ---- Ranges

/// A key that a range of `E`s can select: those are keys, or what it borrows as.
///
/// The impls list the keys, and don't go by `Borrow`, so that a key with just one decides `E`.
pub trait LooseBoundedBy<E> {
    fn compare_end(end: &E, key: &Self) -> Ordering;
}

impl<K: LooseOrd> LooseBoundedBy<K> for K {
    #[inline]
    fn compare_end(end: &K, key: &K) -> Ordering {
        K::cmp(end, key)
    }
}

macro_rules! by_target {
    ($($key:ty),*) => {$(
        impl<T: LooseOrd> LooseBoundedBy<T> for $key {
            #[inline]
            fn compare_end(end: &T, key: &Self) -> Ordering {
                T::cmp(end, &**key)
            }
        }
    )*};
}

by_target!(&T, Box<T>, Rc<T>, Arc<T>);

macro_rules! by_query {
    ($([$($generics:tt)*] $key:ty: $end:ty,)*) => {$(
        impl<'e, $($generics)*> LooseBoundedBy<$end> for $key {
            #[inline]
            fn compare_end(end: &$end, key: &Self) -> Ordering {
                LooseComparable::compare(end, key)
            }
        }
    )*};
}

by_query! {
    [] String: &'e str,
    [] BoxStr: &'e str,
    [] RcStr: &'e str,
    [] ArcStr: &'e str,
    [] CowStr<'_>: &'e str,
    [T: LooseOrd] Vec<T>: &'e [T],
    [T: LooseOrd] BoxSlice<T>: &'e [T],
    [T: LooseOrd] RcSlice<T>: &'e [T],
    [T: LooseOrd] ArcSlice<T>: &'e [T],
    [T: LooseOrd + Clone] CowSlice<'_, T>: &'e [T],
}
