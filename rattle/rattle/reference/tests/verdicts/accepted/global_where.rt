// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= valid

trait A {
    type X;
}
impl A for bool {
    type X = u8;
}
fn h(x: <bool as A>::X) -> u8
where
    bool: A,
{
    x
}
fn main() -> u8 { 0 }
