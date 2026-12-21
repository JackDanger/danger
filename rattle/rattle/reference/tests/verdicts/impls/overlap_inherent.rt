// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= invalid: two impls overlap

struct W<T>(T);
impl W<u8> {
    fn f() {}
}
impl<T> W<T> {
    fn f() {}
}
fn main() -> u8 { 0 }
