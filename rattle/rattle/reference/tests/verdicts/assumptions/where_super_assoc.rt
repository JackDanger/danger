// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= invalid: a bound doesn't hold

trait N {}
trait B {
    type X;
}
trait A: B where
    Self::X: N,
{
}
fn h<T: A>() {}
fn main() -> u8 { 0 }
