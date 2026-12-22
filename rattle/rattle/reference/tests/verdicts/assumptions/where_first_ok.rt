// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= undecided: an assumption has a rival for a goal with unknowns

trait A<T> {}
impl<S> A<u16> for S {}
fn g<S: A<T>, T>() {}
fn h<S: A<u8>>() {
    g::<S, _>();
    g::<S, u16>();
}
fn main() -> u8 { 0 }
