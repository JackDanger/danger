// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= invalid: a bound doesn't hold

trait A {
    type X;
    fn f(self) -> Self::X;
}
impl A for u8 {
    type X = bool;
    fn f(self) -> bool { true }
}
impl A for u16 {
    type X = bool;
    fn f(self) -> bool { true }
}
fn main() -> u8 {
    let _: bool = A::f(1);
    0
}
