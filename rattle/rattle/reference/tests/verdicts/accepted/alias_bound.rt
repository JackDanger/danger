// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= valid

trait B {}
trait C: B {}
trait A {
    type X: C;
}
fn g<T: B>() {}
fn h<T: A>() { g::<T::X>(); }
fn main() -> u8 { 0 }
