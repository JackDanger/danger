// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= undecided: a bound needs itself

trait A {}
struct W<T>(T);
unsafe impl<T: A> Send for W<T> {}
impl<T> A for T where W<T>: Send {}
fn g<T: Send>() {}
fn main() -> u8 {
    g::<W<u8>>();
    0
}
