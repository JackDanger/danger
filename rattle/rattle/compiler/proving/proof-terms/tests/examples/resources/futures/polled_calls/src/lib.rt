// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Calls in an `async fn`, whose clauses read `this-call`. That is the poll that makes them.

fn asks(number: u8) -> u8
    requires { 0 ≤ this-call.lock_limit }
{
    number
}

#[total]
fn tells(number: u8) -> u8
    ensures { (0 ≤ this-call.lock_limit) × (result ≡ number) }
{
    number
}

async fn pause() {}

pub async fn around_an_await() -> u8 {
    let first = asks(1);
    pause().await;
    let mut turns = 0u8;
    while turns < 3 {
        asks(turns);
        turns += 1;
    }
    asks(first)
}

pub async fn kept() -> u8
    ensures { result ≡ 1 }
{
    let number = tells(1);
    pause().await;
    number
}

#[total]
pub async fn ends() -> u8 {
    tells(1)
}

pub trait Asks {
    fn ask(&self, number: u8)
        requires { 0 ≤ this-call.lock_limit };
}

pub async fn through_a_dyn(it: &dyn Asks) {
    it.ask(1)
}

pub async fn through_a_bound<T: Asks>(it: &T) {
    it.ask(1)
}
