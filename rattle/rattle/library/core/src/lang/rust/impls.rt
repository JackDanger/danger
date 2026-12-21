// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A generic type needs loose impls of its own, since its lawful ones ask laws of its contents.

use super::{LooseEq, LooseHash, LooseOrd, LoosePartialEq, LoosePartialOrd, blocks};
use crate::cell::{Cell, OnceCell, RefCell};
use crate::cmp::{Ordering, Reverse};
use crate::hash::Hasher;

/// The five loose impls of a type that compares and hashes as a view of it does. Its contents' type is `T`,
/// and the brackets have whatever follows `T`'s bound among the parameters.
#[macro_export]
macro_rules! loose_like {
    ([$($more:tt)*] $ty:ty, |$it:ident| $view:expr) => {
        $crate::lang::rust::loose_equality!([$($more)*] $ty, |$it| $view);
        $crate::lang::rust::loose_beyond_equality!([$($more)*] $ty, |$it| $view);
    };
}

/// The first of them. The mark is for its method.
#[macro_export]
macro_rules! loose_equality {
    ($(#[$mark:meta])? [$($more:tt)*] $ty:ty, |$it:ident| $view:expr) => {
        impl<T: $crate::lang::rust::LoosePartialEq $($more)*> $crate::lang::rust::LoosePartialEq for $ty {
            $(#[$mark])?
            #[inline]
            fn eq(&self, other: &Self) -> bool {
                let $it = self;
                let ours = $view;
                let $it = other;
                let theirs = $view;
                $crate::lang::rust::LoosePartialEq::eq(ours, theirs)
            }
        }
    };
}

/// The other four, which serve alone where equality takes two types of contents.
#[macro_export]
macro_rules! loose_beyond_equality {
    ($(#[$mark:meta])? [$($more:tt)*] $ty:ty, |$it:ident| $view:expr) => {
        impl<T: $crate::lang::rust::LooseEq $($more)*> $crate::lang::rust::LooseEq for $ty {}

        impl<T: $crate::lang::rust::LoosePartialOrd $($more)*> $crate::lang::rust::LoosePartialOrd for $ty {
            $(#[$mark])?
            #[inline]
            fn partial_cmp(&self, other: &Self) -> Option<$crate::cmp::Ordering> {
                let $it = self;
                let ours = $view;
                let $it = other;
                let theirs = $view;
                $crate::lang::rust::LoosePartialOrd::partial_cmp(ours, theirs)
            }
        }

        impl<T: $crate::lang::rust::LooseOrd $($more)*> $crate::lang::rust::LooseOrd for $ty {
            $(#[$mark])?
            #[inline]
            fn cmp(&self, other: &Self) -> $crate::cmp::Ordering {
                let $it = self;
                let ours = $view;
                let $it = other;
                let theirs = $view;
                $crate::lang::rust::LooseOrd::cmp(ours, theirs)
            }
        }

        impl<T: $crate::lang::rust::LooseHash $($more)*> $crate::lang::rust::LooseHash for $ty {
            $(#[$mark])?
            #[inline]
            fn hash<H: $crate::hash::Hasher>(&self, state: &mut H) {
                let $it = self;
                let ours = $view;
                $crate::lang::rust::LooseHash::hash(ours, state);
            }
        }
    };
}

loose_like!([] &mut [T], |it| &&**it);
loose_beyond_equality!([, const N: usize] [T; N], |it| &it.as_slice());
loose_equality!(#[partial] [+ Copy] Cell<T>, |it| &it.get());
loose_beyond_equality!(#[partial] [+ Copy] Cell<T>, |it| &it.get());
loose_equality!(#[partial] [] RefCell<T>, |it| &*it.borrow());
loose_beyond_equality!(#[partial] [] RefCell<T>, |it| &*it.borrow());
loose_like!([] OnceCell<T>, |it| &it.get());

// ---- References

macro_rules! equal_by_target {
    ($($left:ty, $right:ty);*) => {$(
        impl<'b, T: LoosePartialEq<U>, U> LoosePartialEq<$right> for $left {
            #[inline]
            fn eq(&self, other: &$right) -> bool {
                T::eq(&**self, &**other)
            }
        }
    )*};
}

equal_by_target!(&T, &'b U; &T, &'b mut U; &mut T, &'b U; &mut T, &'b mut U);

macro_rules! beyond_equality_by_target {
    ($($left:ty, $right:ty);*) => {$(
        impl<T: LooseEq> LooseEq for $left {}

        impl<'b, T: LoosePartialOrd<U>, U> LoosePartialOrd<$right> for $left {
            #[inline]
            fn partial_cmp(&self, other: &$right) -> Option<Ordering> {
                T::partial_cmp(&**self, &**other)
            }
        }

        impl<T: LooseOrd> LooseOrd for $left {
            #[inline]
            fn cmp(&self, other: &Self) -> Ordering {
                T::cmp(&**self, &**other)
            }
        }

        impl<T: LooseHash> LooseHash for $left {
            #[inline]
            fn hash<H: Hasher>(&self, state: &mut H) {
                T::hash(&**self, state);
            }
        }
    )*};
}

beyond_equality_by_target!(&T, &'b U; &mut T, &'b mut U);

// ---- `Reverse`

impl<T: LoosePartialEq> LoosePartialEq for Reverse<T> {
    fn eq(&self, other: &Self) -> bool {
        T::eq(&self.0, &other.0)
    }
}

impl<T: LooseEq> LooseEq for Reverse<T> {}

impl<T: LoosePartialOrd> LoosePartialOrd for Reverse<T> {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        T::partial_cmp(&other.0, &self.0)
    }
}

impl<T: LooseOrd> LooseOrd for Reverse<T> {
    fn cmp(&self, other: &Self) -> Ordering {
        T::cmp(&other.0, &self.0)
    }
}

impl<T: LooseHash> LooseHash for Reverse<T> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        T::hash(&self.0, state);
    }
}

// ---- Slices

impl<'b, T: LoosePartialEq<U>, U> LoosePartialEq<&'b [U]> for &[T] {
    fn eq(&self, other: &&'b [U]) -> bool {
        are_equal(*self, *other)
    }
}

impl<T: LoosePartialEq<U>, U, const N: usize> LoosePartialEq<[U; N]> for &[T] {
    fn eq(&self, other: &[U; N]) -> bool {
        are_equal(*self, other.as_slice())
    }
}

impl<'b, T: LoosePartialEq<U>, U, const N: usize> LoosePartialEq<&'b [U; N]> for &[T] {
    fn eq(&self, other: &&'b [U; N]) -> bool {
        are_equal(*self, other.as_slice())
    }
}

impl<T: LoosePartialEq<U>, U, const N: usize> LoosePartialEq<[U; N]> for [T; N] {
    #[inline]
    fn eq(&self, other: &[U; N]) -> bool {
        are_equal(self.as_slice(), other.as_slice())
    }
}

impl<'b, T: LoosePartialEq<U>, U, const N: usize> LoosePartialEq<&'b [U]> for [T; N] {
    fn eq(&self, other: &&'b [U]) -> bool {
        are_equal(self.as_slice(), *other)
    }
}

impl<T: LooseEq> LooseEq for &[T] {}

impl<T: LoosePartialOrd> LoosePartialOrd for &[T] {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        partial_order(*self, *other)
    }
}

impl<T: LooseOrd> LooseOrd for &[T] {
    fn cmp(&self, other: &Self) -> Ordering {
        order(*self, *other)
    }
}

impl<T: LooseHash> LooseHash for &[T] {
    fn hash<H: Hasher>(&self, state: &mut H) {
        hash_all(*self, state);
    }
}

#[inline(always)]
pub(super) fn are_equal<T: LoosePartialEq<U>, U>(left: &[T], right: &[U]) -> bool {
    if let Ok(answer) = T::eq_in_bulk(left, right) {
        return answer;
    }

    let len = left.len();
    if len != right.len() {
        return false;
    }

    let mut index = 0;
    while index < len {
        if !T::eq(&left[index], &right[index]) {
            return false;
        }
        index += 1;
    }
    true
}

fn partial_order<T: LoosePartialOrd>(left: &[T], right: &[T]) -> Option<Ordering> {
    if let Ok(answer) = T::partial_cmp_in_bulk(left, right) {
        return answer;
    }

    let (len, other_len) = (left.len(), right.len());
    let both = len.min(other_len);
    let mut index = 0;
    while index < both {
        match T::partial_cmp(&left[index], &right[index])? {
            Ordering::Equal => index += 1,
            unequal => return Some(unequal),
        }
    }
    Some(Ord::cmp(&len, &other_len))
}

fn order<T: LooseOrd>(left: &[T], right: &[T]) -> Ordering {
    if let Ok(answer) = T::cmp_in_bulk(left, right) {
        return answer;
    }

    let (len, other_len) = (left.len(), right.len());
    let both = len.min(other_len);
    let mut index = 0;
    while index < both {
        match T::cmp(&left[index], &right[index]) {
            Ordering::Equal => index += 1,
            unequal => return unequal,
        }
    }
    Ord::cmp(&len, &other_len)
}

fn hash_all<T: LooseHash, H: Hasher>(items: &[T], state: &mut H) {
    state.write_usize(items.len());
    T::hash_slice(items, state);
}

// ---- Tuples

macro_rules! by_field {
    ([$($mark:tt)*] $($field:tt $ty:ident)*) => {
        $($mark)*
        impl<$($ty: LoosePartialEq),*> LoosePartialEq for ($($ty,)*) {
            fn eq(&self, other: &Self) -> bool {
                $($ty::eq(&self.$field, &other.$field))&&*
            }
        }

        $($mark)*
        impl<$($ty: LooseEq),*> LooseEq for ($($ty,)*) {}

        $($mark)*
        impl<$($ty: LoosePartialOrd),*> LoosePartialOrd for ($($ty,)*) {
            fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
                $(match $ty::partial_cmp(&self.$field, &other.$field)? {
                    Ordering::Equal => {}
                    unequal => return Some(unequal),
                })*
                Some(Ordering::Equal)
            }
        }

        $($mark)*
        impl<$($ty: LooseOrd),*> LooseOrd for ($($ty,)*) {
            fn cmp(&self, other: &Self) -> Ordering {
                $(match $ty::cmp(&self.$field, &other.$field) {
                    Ordering::Equal => {}
                    unequal => return unequal,
                })*
                Ordering::Equal
            }
        }

        $($mark)*
        impl<$($ty: LooseHash),*> LooseHash for ($($ty,)*) {
            fn hash<State: Hasher>(&self, state: &mut State) {
                $($ty::hash(&self.$field, state);)*
            }
        }
    };
}

crate::impl_for_each_tuple!(by_field);
