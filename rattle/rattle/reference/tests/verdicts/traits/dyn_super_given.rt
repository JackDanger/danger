// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= undecided: a dyn leaves out an associated type

trait A {
    type X;
}
trait B: A<X = u8> {}
fn f(_: &dyn B) {}
fn main() -> u8 { 0 }
