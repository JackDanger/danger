// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Unwrapping, for a caller that proves which variant it has.

use crate::hint::unreachable_unchecked;

impl<T> Option<T> {
    #[inline]
    pub const unsafe fn unwrap_unchecked(self) -> T
        requires { self ≢ None }
        ensures { self ≡ Some result }
    {
        match self {
            Some(value) => value,
            None => unsafe { unreachable_unchecked() },
        }
    }
}

impl<T, E> Result<T, E> {
    #[inline]
    pub unsafe fn unwrap_unchecked(self) -> T
        requires { (error : E) → self ≢ Err error }
        ensures { self ≡ Ok result }
    {
        match self {
            Ok(value) => value,
            Err(_) => unsafe { unreachable_unchecked() },
        }
    }
}

impl<T: Drop, E> Result<T, E> {
    #[inline]
    pub unsafe fn unwrap_err_unchecked(self) -> E
        requires { (value : T) → self ≢ Ok value }
        ensures { self ≡ Err result }
    {
        match self {
            Ok(_) => unsafe { unreachable_unchecked() },
            Err(error) => error,
        }
    }
}
