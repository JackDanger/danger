// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= undecided: an assumption has a rival for a goal with unknowns

trait B<T> {}
trait A {
    type X: B<u8>;
}
fn g<S: B<T>, T>() -> Option<T> { None }
fn h<T: A>()
where
    T::X: B<u16>,
{
    let x = g::<T::X, _>();
    let _ = x.is_some();
    let _: Option<u16> = x;
}
fn main() -> u8 { 0 }
