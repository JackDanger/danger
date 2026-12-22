// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= invalid: a member isn't as declared

trait A {
    fn f<F: Fn() -> u8>(f: &F);
}
impl A for u8 {
    fn f<F: Fn() -> u16>(f: &F) {}
}
fn main() -> u8 { 0 }
