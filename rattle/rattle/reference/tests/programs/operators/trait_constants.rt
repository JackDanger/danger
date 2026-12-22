// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= returns 28

trait T { const N: u8; const M: u8 = 7; fn twice() -> u8 { Self::N * 2 } }
#[derive(Drop)] struct A; #[derive(Drop)] struct B<X>(X);
impl T for A { const N: u8 = 3; }
impl<X: T> T for B<X> { const N: u8 = X::N + 1; const M: u8 = 1; }
fn f<X: T>() -> u8 { X::N + X::M }
fn test() -> u8 { f::<A>() + f::<B<A>>() + <B<B<A>> as T>::twice() + A::N }
fn main() -> u8 { test() }
