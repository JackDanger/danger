// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= invalid: a bound doesn't hold

trait T {}
struct S<X: T>(X);
struct W(S<u8>);
fn main() -> u8 { 0 }
