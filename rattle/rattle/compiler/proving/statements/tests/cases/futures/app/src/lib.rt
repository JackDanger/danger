// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each kind of `async fn`.

use core::future::Future;

#[total]
pub async fn set(target: &mut u8, value: &u8)
    ensures { target.new ≡ value.now }
    canceled { target.new ≡ target.old }
{
    *target = *value;
}

/// Each poll ends if the inner future's methods do.
#[total]
pub async fn or_else<F: Future + Drop>(future: F, is_wanted: bool, other: F::Output) -> F::Output
where
    F::Output: Drop,
    requires { F-Future.reaches future future Poll.Pending }
    ensures { (result ≡ other) ⊎ ((last : F) × F-Future.reaches future last (Poll.Ready result)) }
    canceled { (last : F) × F-Future.reaches future last Poll.Pending × F-Drop.dropped last }
{
    if is_wanted { future.await } else { other }
}

/// It is linear, since `T` may be.
async fn identity<T>(x: T) -> T
    ensures { result ≡ x }
{
    x
}

#[linear]
pub async fn divide(x: u8, y: u8) -> u8
    total_if { ⊤ }
    panics_only_if { y ≡ 0 }
{
    x / y
}

pub struct Counter {
    pub count: u8,
}

impl Counter {
    pub async fn reset(&mut self)
        ensures is_zero { self.new.count ≡ 0 }
        canceled is_same { self.new ≡ self.old }
    {
        self.count = 0;
    }
}
