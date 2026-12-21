// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= undecided: a bound stays undecided

trait B {
    type X;
}
impl B for u8 {
    type X = bool;
}
trait A {}
impl A for bool {}
impl A for <u8 as B>::X {}
fn main() -> u8 { 0 }
