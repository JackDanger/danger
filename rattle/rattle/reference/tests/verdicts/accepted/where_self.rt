// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= valid

trait N {}
trait A where
    Self: N,
{
}
fn g<T: N>() {}
fn h<T: A>() { g::<T>() }
fn main() -> u8 { 0 }
