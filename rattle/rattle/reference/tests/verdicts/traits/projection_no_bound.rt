// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= invalid: a bound doesn't hold

trait A {
    type X;
}
struct W<T>(<T as A>::X);
fn main() -> u8 { 0 }
