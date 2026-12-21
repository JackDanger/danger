// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= invalid: a bound is ambiguous

trait A {}
impl A for bool {}
fn g<T: A>() {}
fn main() -> u8 {
    g();
    0
}
