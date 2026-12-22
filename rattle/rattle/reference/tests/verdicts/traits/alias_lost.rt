// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= invalid: a bound doesn't hold

trait B {}
trait A {
    type X: B;
}
fn g<T: B>() {}
fn h<U, T: A<X = U>>() { g::<U>(); }
fn main() -> u8 { 0 }
