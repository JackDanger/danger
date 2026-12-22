// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= valid

struct W<T>(T);
trait A<T> {}
impl A<u8> for bool {}
impl<T> A<W<T>> for bool where bool: A<T> {}
fn g<T>() -> Option<*const T>
where
    bool: A<T>,
{
    None
}
fn main() -> u8 {
    let x = g();
    let _ = x.is_some();
    let _: Option<*const W<W<u8>>> = x;
    0
}
