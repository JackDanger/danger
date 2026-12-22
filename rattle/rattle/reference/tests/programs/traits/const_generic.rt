// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= returns 0

trait A {}
impl<const N: usize> A for [u8; N] {}
fn g<T: A>() {}
fn main() -> u8 {
    g::<[u8; 3]>();
    0
}
