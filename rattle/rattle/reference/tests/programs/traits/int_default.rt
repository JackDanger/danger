// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= returns 0

trait A {
    type X;
    fn f(self) -> Self::X;
}
impl A for u8 {
    type X = u8;
    fn f(self) -> u8 { 1 }
}
impl A for i32 {
    type X = bool;
    fn f(self) -> bool { true }
}
fn main() -> u8 {
    let _: bool = A::f(1);
    0
}
