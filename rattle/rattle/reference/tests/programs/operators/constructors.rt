// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= returns 25

#[derive(Drop)] struct W(u8); #[derive(Drop)] enum E { P(u8, u8) }
fn two<T, F: FnOnce(u8, u8) -> T>(f: F) -> T { f(3, 4) }
fn test() -> u8 { let w = Some(5).map(W); let E::P(a, b) = two(E::P); let f = Some; let mut n = 0; for o in (1..4u8).map(Some) { n += o.unwrap(); } w.unwrap().0 + a * b + f(2u8).unwrap() + n }
fn main() -> u8 { test() }
