// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Function pointers' addresses.

use crate::cmp::Ordering;
use crate::hash::{Hash, Hasher};
use crate::intrinsics;
use crate::lang::rust::{LooseEq, LooseHash, LooseOrd, LoosePartialEq, LoosePartialOrd};
use crate::ptr::NonNull;

/// A function pointer that isn't `extern`, whatever its parameters and the lifetimes that it binds. A function's
/// name needs a cast to be one. Each is `Copy`, but this bound doesn't say so.
#[lang = "fn_ptr"]
pub trait FnPtr {}

/// The pointer's address. One function may have several addresses, and several functions one.
#[inline]
pub fn fn_addr<F: FnPtr>(pointer: F) -> usize {
    as_non_null(pointer).as_ptr().addr()
}

#[inline]
fn as_non_null<F: FnPtr>(pointer: F) -> NonNull<u8> {
    unsafe { intrinsics::transmute(pointer) }
}

#[inline]
pub fn fn_addr_eq<F: FnPtr, G: FnPtr>(one: F, other: G) -> bool {
    fn_addr(one) == fn_addr(other)
}

// A contract doesn't see an address, so only the dialect's comparisons can go by it.

#[lang = "partial_eq_for_fn_ptr"]
impl<F: FnPtr + Copy> LoosePartialEq for F {
    #[inline]
    fn eq(&self, other: &F) -> bool {
        fn_addr_eq(*self, *other)
    }
}

#[lang = "eq_for_fn_ptr"]
impl<F: FnPtr + Copy> LooseEq for F {}

#[lang = "partial_ord_for_fn_ptr"]
impl<F: FnPtr + Copy> LoosePartialOrd for F {
    #[inline]
    fn partial_cmp(&self, other: &F) -> Option<Ordering> {
        Some(order(*self, *other))
    }
}

#[lang = "ord_for_fn_ptr"]
impl<F: FnPtr + Copy> LooseOrd for F {
    #[inline]
    fn cmp(&self, other: &F) -> Ordering {
        order(*self, *other)
    }
}

#[lang = "hash_for_fn_ptr"]
impl<F: FnPtr + Copy> LooseHash for F {
    #[inline]
    fn hash<H: Hasher>(&self, state: &mut H) {
        Hash::hash(&fn_addr(*self), state)
    }
}

#[inline]
fn order<F: FnPtr>(one: F, other: F) -> Ordering {
    Ord::cmp(&fn_addr(one), &fn_addr(other))
}
