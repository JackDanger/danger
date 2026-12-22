// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A closure's `ensures` speaks of the future that it gives.

fn apply<T, F: FnOnce(u8) -> T>(f: F, x: u8) -> T
    requires { F-FnOnce.pre f x }
    ensures { F-FnOnce.post f x result }
{
    f(x)
}

pub async fn same(x: u8) -> u8
    ensures { result ≡ x }
{
    let start = |y: u8|
        ensures fresh { result-Future.reaches result result Poll.Pending }
        ensures gives { (now : _) (out : ℕ) → result-Future.reaches result now (Poll.Ready out) → out ≡ y }
    { futures::ready(y) };
    apply(start, x).await
}
