// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= returns 0

trait A<T> {}
impl A<u8> for bool {}
fn g<T>()
where
    bool: A<T>,
{
}
fn main() -> u8 {
    g();
    0
}
