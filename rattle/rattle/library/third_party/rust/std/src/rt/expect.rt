// Modified by Anthropic, 2026-12-14

//! In an unconfined crate, these take the place of `core`'s silent traits.

use crate::fmt::Debug;

pub trait Expect {
    type Value;

    ghost holds: { Self → Self-Value → Type 0 };

    #[unconfined]
    #[track_caller]
    fn expect(self, message: &str) -> Self::Value
        ensures { holds self result };
}

impl<T> Expect for Option<T> {
    type Value = T;

    ghost holds = { λ it value. it ≡ Some value };

    #[inline]
    #[partial]
    #[unconfined]
    #[track_caller]
    fn expect(self, message: &str) -> T
        total_if { (value : T) × (self ≡ Some value) }
        panics_only_if { self ≡ None }
    {
        match self {
            Some(value) => value,
            None => super::panic_with(message),
        }
    }
}

impl<T, E: Debug> Expect for Result<T, E> {
    type Value = T;

    ghost holds = { λ it value. it ≡ Ok value };

    #[inline]
    #[partial]
    #[unconfined]
    #[track_caller]
    fn expect(self, message: &str) -> T
        total_if { (value : T) × (self ≡ Ok value) }
        panics_only_if { (error : E) × (self ≡ Err error) }
    {
        match self {
            Ok(value) => value,
            Err(error) => failed(message, &error),
        }
    }
}

pub trait ExpectErr {
    type Error;

    ghost holds: { Self → Self-Error → Type 0 };

    #[unconfined]
    #[track_caller]
    fn expect_err(self, message: &str) -> Self::Error
        ensures { holds self result };
}

impl<T: Debug, E> ExpectErr for Result<T, E> {
    type Error = E;

    ghost holds = { λ it error. it ≡ Err error };

    #[inline]
    #[partial]
    #[unconfined]
    #[track_caller]
    fn expect_err(self, message: &str) -> E
        total_if { (error : E) × (self ≡ Err error) }
        panics_only_if { (value : T) × (self ≡ Ok value) }
    {
        match self {
            Ok(value) => failed(message, &value),
            Err(error) => error,
        }
    }
}

pub trait Unwrap {
    type Value;

    ghost holds: { Self → Self-Value → Type 0 };

    #[unconfined]
    #[track_caller]
    fn unwrap(self) -> Self::Value
        ensures { holds self result };
}

impl<T, E: Debug> Unwrap for Result<T, E> {
    type Value = T;

    ghost holds = { λ it value. it ≡ Ok value };

    #[inline]
    #[partial]
    #[unconfined]
    #[track_caller]
    fn unwrap(self) -> T
        total_if { (value : T) × (self ≡ Ok value) }
        panics_only_if { (error : E) × (self ≡ Err error) }
    {
        match self {
            Ok(value) => value,
            Err(error) => failed("called `Result::unwrap()` on an `Err` value", &error),
        }
    }
}

pub trait UnwrapErr {
    type Error;

    ghost holds: { Self → Self-Error → Type 0 };

    #[unconfined]
    #[track_caller]
    fn unwrap_err(self) -> Self::Error
        ensures { holds self result };
}

impl<T: Debug, E> UnwrapErr for Result<T, E> {
    type Error = E;

    ghost holds = { λ it error. it ≡ Err error };

    #[inline]
    #[partial]
    #[unconfined]
    #[track_caller]
    fn unwrap_err(self) -> E
        total_if { (error : E) × (self ≡ Err error) }
        panics_only_if { (value : T) × (self ≡ Ok value) }
    {
        match self {
            Ok(value) => failed("called `Result::unwrap_err()` on an `Ok` value", &value),
            Err(error) => error,
        }
    }
}

#[cold]
#[inline(never)]
#[partial]
#[unconfined]
#[track_caller]
fn failed<T: Debug>(message: &str, value: &T) -> ! {
    crate::panic!("{message}: {value:?}")
}
