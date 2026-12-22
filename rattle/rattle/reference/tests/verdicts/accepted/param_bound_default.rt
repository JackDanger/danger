// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= valid

trait N {}
fn g<T: N>() {}
trait A<U: N> {
    fn f(&self) { g::<U>() }
}
fn main() -> u8 { 0 }
