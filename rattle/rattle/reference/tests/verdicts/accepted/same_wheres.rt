// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= valid

trait A<T> {}
trait B: A<u8> {}
fn g<S: A<T>, T>() {}
fn h<S: A<u8> + B>() { g::<S, _>(); }
fn main() -> u8 { 0 }
