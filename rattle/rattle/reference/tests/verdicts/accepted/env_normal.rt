// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= valid

trait B {}
trait A {
    type X;
}
fn g<T: B>() {}
fn h<U, T: A<X = U>>()
where
    T::X: B,
{
    g::<U>();
}
fn main() -> u8 { 0 }
