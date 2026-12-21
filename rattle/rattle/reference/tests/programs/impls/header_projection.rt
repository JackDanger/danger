// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= returns 0

trait B {
    type X;
}
impl B for u8 {
    type X = bool;
}
trait A {}
impl<T: B> A for (T, T::X) {}
fn g<T: A>() {}
fn main() -> u8 {
    g::<(u8, _)>();
    0
}
