// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= invalid: a bound doesn't hold

trait N {}
trait A {
    type X: N;
}
impl A for u8 {
    type X = u8;
}
fn main() -> u8 { 0 }
