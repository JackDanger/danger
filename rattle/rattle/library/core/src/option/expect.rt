// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! These are traits so that an unconfined crate's prelude can replace them with ones that print.

pub trait Expect {
    type Value;

    ghost holds: { Self → Self-Value → Type 0 };

    #[track_caller]
    fn expect(self, message: &str) -> Self::Value
        ensures { holds self result };
}

impl<T> Expect for Option<T> {
    type Value = T;

    ghost holds = { λ it value. it ≡ Some value };

    #[inline]
    #[track_caller]
    fn expect(self, message: &str) -> T
        panics_only_if { self ≡ None }
    {
        match self {
            Some(value) => value,
            None => crate::panicking::abort(message),
        }
    }
}

impl<T, E> Expect for Result<T, E> {
    type Value = T;

    ghost holds = { λ it value. it ≡ Ok value };

    #[inline]
    #[track_caller]
    fn expect(self, message: &str) -> T
        panics_only_if { (error : E) × (self ≡ Err error) }
    {
        match self {
            Ok(value) => value,
            Err(_) => crate::panicking::abort(message),
        }
    }
}

pub trait ExpectErr {
    type Error;

    ghost holds: { Self → Self-Error → Type 0 };

    #[track_caller]
    fn expect_err(self, message: &str) -> Self::Error
        ensures { holds self result };
}

impl<T, E> ExpectErr for Result<T, E> {
    type Error = E;

    ghost holds = { λ it error. it ≡ Err error };

    #[inline]
    #[track_caller]
    fn expect_err(self, message: &str) -> E
        panics_only_if { (value : T) × (self ≡ Ok value) }
    {
        match self {
            Err(value) => value,
            Ok(_) => crate::panicking::abort(message),
        }
    }
}

pub trait Unwrap {
    type Value;

    ghost holds: { Self → Self-Value → Type 0 };

    #[track_caller]
    fn unwrap(self) -> Self::Value
        ensures { holds self result };
}

impl<T, E> Unwrap for Result<T, E> {
    type Value = T;

    ghost holds = { λ it value. it ≡ Ok value };

    #[inline]
    #[track_caller]
    fn unwrap(self) -> T
        panics_only_if { (error : E) × (self ≡ Err error) }
    {
        match self {
            Ok(value) => value,
            Err(_) => crate::panicking::abort("called `Result::unwrap()` on an `Err` value"),
        }
    }
}

pub trait UnwrapErr {
    type Error;

    ghost holds: { Self → Self-Error → Type 0 };

    #[track_caller]
    fn unwrap_err(self) -> Self::Error
        ensures { holds self result };
}

impl<T, E> UnwrapErr for Result<T, E> {
    type Error = E;

    ghost holds = { λ it error. it ≡ Err error };

    #[inline]
    #[track_caller]
    fn unwrap_err(self) -> E
        panics_only_if { (value : T) × (self ≡ Ok value) }
    {
        match self {
            Ok(_) => crate::panicking::abort("called `Result::unwrap_err()` on an `Ok` value"),
            Err(error) => error,
        }
    }
}
