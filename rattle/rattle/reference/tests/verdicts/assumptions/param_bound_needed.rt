// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= invalid: a bound doesn't hold

trait N {}
trait A<U: N> {}
fn h<U, T: A<U>>() {}
fn main() -> u8 { 0 }
