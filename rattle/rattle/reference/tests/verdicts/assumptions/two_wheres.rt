// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= undecided: an assumption has a rival for a goal with unknowns

trait A<T> {}
fn g<S: A<T>, T>() {}
fn h<S: A<u8> + A<u16>>() { g::<S, _>(); }
fn main() -> u8 { 0 }
