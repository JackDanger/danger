// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= invalid: a member isn't as declared

trait A {
    fn f() -> u8;
}
impl A for u8 {
    fn f() -> u16 { 1 }
}
fn main() -> u8 { 0 }
