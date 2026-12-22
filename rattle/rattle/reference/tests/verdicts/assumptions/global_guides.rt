// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= undecided: an assumption has a rival for a goal with unknowns

trait A<T> {}
impl A<u8> for bool {}
impl A<u16> for bool {}
fn g<T>()
where
    bool: A<T>,
{
}
fn h()
where
    bool: A<u8>,
{
    g();
}
fn main() -> u8 { 0 }
