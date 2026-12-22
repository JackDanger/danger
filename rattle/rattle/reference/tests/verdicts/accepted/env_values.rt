// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= valid

trait A {
    type X;
}
fn h<V: A<X = u8>, U: A<X = V::X>, T: A<X = U::X>>(x: T::X) -> u8 { x }
fn main() -> u8 { 0 }
