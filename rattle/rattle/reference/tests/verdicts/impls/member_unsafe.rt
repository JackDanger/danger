// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= invalid: a member isn't as declared

trait A {
    fn f();
}
impl A for u8 {
    unsafe fn f() {}
}
fn main() -> u8 { 0 }
