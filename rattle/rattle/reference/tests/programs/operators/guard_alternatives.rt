// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= returns 118

#[derive(Drop)] enum E { A(u8), B(u8, u8) }
fn f(e: E) -> u8 { match e { E::A(x) | E::B(x, _) | E::B(_, x) if x > 3 => x, _ => 100 } }
fn test() -> u8 { f(E::A(4)) + f(E::B(1, 9)) + f(E::B(5, 9)) + f(E::A(0)) }
fn main() -> u8 { test() }
