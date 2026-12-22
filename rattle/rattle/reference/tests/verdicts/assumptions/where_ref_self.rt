// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= invalid: a bound doesn't hold

trait N {}
struct W<T>(T);
trait A: Copy where
    W<Self>: N,
{
}
fn h<T: A>() {}
fn main() -> u8 { 0 }
