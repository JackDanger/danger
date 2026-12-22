// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= returns 0

trait A {
    type X;
    type Y;
}
impl A for u8 {
    type X = Self::Y;
    type Y = bool;
}
fn main() -> u8 {
    let _: <u8 as A>::X = true;
    0
}
