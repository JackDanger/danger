// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= undecided: a dyn's bound mentions Self

trait A<T> {}
trait B: A<*const Self> {}
fn f(_: &dyn B) {}
fn main() -> u8 { 0 }
