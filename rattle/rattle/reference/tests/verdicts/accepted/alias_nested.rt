// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= valid

trait A {
    type X: A;
}
fn g<T: A>() {}
fn h<T: A>() { g::<<<T::X as A>::X as A>::X>(); }
fn main() -> u8 { 0 }
