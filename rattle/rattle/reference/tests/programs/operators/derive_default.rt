// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= returns 0

fn all<const N: usize>(a: [bool; N]) -> u8 { let mut i = 0; while i < a.len() { if !a[i] { return i as u8 + 1; } i += 1; } 0 }
#[derive(Drop)] struct No;
#[derive(Drop, Default)] enum E<T> { A(T), #[default] B }
#[derive(Drop, Default, PartialEq)] struct S<T> { a: u8, pub b: Option<T>, c: char, d: T }
#[derive(Clone, Copy, Default, PartialEq)] struct U;
impl Clone for No { fn clone(&self) -> No { No } } impl Copy for No {}
fn test() -> u8 { let e: E<No> = E::default(); let s = S { a: 4, ..Default::default() }; { let r_ = all([match e { E::B => true, _ => false }, s == S { a: 4, b: None, c: '\0', d: 0i64 }, U::default() == U]); if r_ != 0 { return r_; } } let p = (Box::new(1u8), 2u8); { let r_ = all([p.clone() == p]); if r_ != 0 { return r_; } } 0 }
fn main() -> u8 { test() }
