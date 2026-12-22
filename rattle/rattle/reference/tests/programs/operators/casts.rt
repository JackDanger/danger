// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= returns 142

#[derive(Clone, Copy)] enum E { A, B, C }
#[derive(Clone, Copy)] enum D { A = 5, B = -3, C, E = 0x70 }
#[derive(Clone, Copy)] enum O { A = 9 }
fn test() -> u8 { let d = D::C; let r = &d; (E::C as u64 + E::A as usize as u64 + O::A as u64 + (D::B as i32 + *r as i32 + 20) as u64 + D::E as u64 + (D::B as u8 - 250) as u64 + E::B as u32 as u64) as u8 }
fn main() -> u8 { test() }
