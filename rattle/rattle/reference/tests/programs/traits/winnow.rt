// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= returns 0

trait N {}
trait A<T> {}
impl<S: N> A<u8> for S {}
impl<S> A<u16> for S {}
fn g<T>()
where
    bool: A<T>,
{
}
fn main() -> u8 {
    g();
    0
}
