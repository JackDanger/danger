// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= undecided: an assumption has a rival for a goal with unknowns

trait A<T> {}
impl<S> A<u16> for S {}
fn g<S: A<T>, T>() -> Option<T> { None }
fn h<S: A<u8>>() {
    let x = g::<S, _>();
    let _ = x.is_some();
    let _: Option<u16> = x;
}
fn main() -> u8 { 0 }
