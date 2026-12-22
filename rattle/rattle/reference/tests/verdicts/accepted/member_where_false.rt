// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= valid

trait N {}
trait A {
    fn f(&self)
    where
        Self: N,
    {
    }
}
impl A for u8 {}
fn main() -> u8 { 0 }
