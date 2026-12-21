// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= invalid: a bound doesn't hold

trait C {}
trait B {
    type Y;
}
trait A {
    type X;
}
fn g<T: C>() {}
fn h<U, T: A<X = U>>()
where
    T::X: B,
    <T::X as B>::Y: C,
{
    g::<<U as B>::Y>();
}
fn main() -> u8 { 0 }
