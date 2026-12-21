// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= undecided: an associated type is given twice

trait A {
    type X;
}
fn h<T: A<X = u8> + A<X = u16>>() {}
fn main() -> u8 { 0 }
