// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= invalid: mismatched types

trait A {
    type X;
}
impl<T> A for T {
    type X = u8;
}
fn h<T: A>(x: <T as A>::X) -> u8 { x }
fn main() -> u8 { 0 }
