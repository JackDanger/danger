// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= returns 71

fn test() -> u8 {
let mut b = Buf::new(); b[0] = 9; b[1] += b[2]; bump(&mut b); bump(&mut b[2..]); let r = &mut b; let last = r.len() - 1; r[last] = 1; *r.get_mut(0).unwrap() += 1; sum(r) + sum(&b[1..3]) + b.iter().count() as u8 + sum(&*b) + sum(&Buf::new())
}
#[derive(Drop)] struct Buf { cells: [u8; 5], len: usize }
impl Buf { fn new() -> Buf { Buf { cells: [1, 2, 3, 4, 5], len: 4 } } }
impl core::ops::DerefSlice for Buf { type Elem = u8; fn deref(&self) -> &[u8] { &self.cells[..self.len] } }
impl core::ops::DerefSliceMut for Buf { fn deref_mut(&mut self) -> &mut [u8] { &mut self.cells[..self.len] } }
fn sum(s: &[u8]) -> u8 { let mut n = 0; for x in s { n += x; } n }
fn bump(s: &mut [u8]) { for x in s { *x += 1; } }
fn main() -> u8 { test() }
