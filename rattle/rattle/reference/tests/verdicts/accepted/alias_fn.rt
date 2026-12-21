// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= valid

trait A {
    type I;
    type F: Fn(Self::I) -> u8;
}
fn h<T: A<I = bool>>(f: &T::F) -> u8 { (*f)(true) }
fn main() -> u8 { 0 }
