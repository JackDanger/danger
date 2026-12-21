// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= undecided: a bound needs itself

trait A {}
trait B {}
impl<T: A> B for T {}
impl<T: B> A for T {}
fn g<T: A>() {}
fn main() -> u8 {
    g::<u8>();
    0
}
