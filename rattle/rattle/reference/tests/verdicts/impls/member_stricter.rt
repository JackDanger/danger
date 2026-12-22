// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= invalid: a member isn't as declared

trait N {}
trait A {
    fn f<T>();
}
impl A for u8 {
    fn f<T: N>() {}
}
fn main() -> u8 { 0 }
