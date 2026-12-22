// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= valid

trait A {
    type X;
}
impl<T> A for T {
    type X = u8;
}
fn h<T>(x: <T as A>::X) -> u8 { x }
fn main() -> u8 { 0 }
