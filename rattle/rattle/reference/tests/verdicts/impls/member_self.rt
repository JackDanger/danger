// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= invalid: a member isn't as declared

trait A {
    fn f(&self);
}
impl A for u8 {
    fn f(_: &u8) {}
}
fn main() -> u8 { 0 }
