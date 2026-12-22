// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= valid

trait A {
    type X;
}
trait B: A<X = u8> {}
fn h<T: B>(x: T::X) -> u8 { x }
fn main() -> u8 { 0 }
