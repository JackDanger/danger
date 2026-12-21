// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= 00012 00001 00012 00002 returns 0

mod base; use base::*;
trait Tr { type A; } #[derive(Clone, Copy, Drop)] struct W<T>(T);
impl<T: Clone> Tr for W<T> { type A = u8; }
struct S<X: Tr>(X::A);
fn a<T: Copy>() -> S<W<T>> { S(1) }
fn b<T: Clone>() -> S<W<Option<T>>> { S(2) }
fn main() -> u8 { let S(x) = a::<Option<u8>>(); let S(y) = b::<u8>(); show(&x); show(&y); 0 }
