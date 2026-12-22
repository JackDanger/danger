// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= 00028 00015 65531 65535 20028 50028 20028 50028 00012 00001 00015 65527 65535 00020 00005 00014
//= 00007 00011 00001 00013 65408 65535 00004 00001 00002 00012 00001 00012 00002 00001 returns 0

mod base; use base::*;
struct S { a: u8, b: i32, c: Option<&'static u32>, d: [u16; 3], e: (), f: (bool, i8) }
const K: u32 = (3 + 4) * 2 << 1;
const NEG: i32 = -(K as i32) / 5;
const L: Loud = Loud(K);
static N: u32 = 5;
static A: S = S { f: (true, -128), d: [7; 3], c: Some(&N), e: (), b: -9, a: 1 };
static F: fn(u32) -> u32 = next;
fn next(n: u32) -> u32 { n + 1 }
struct Ring(&'static Ring, u32);
static R1: Ring = Ring(&R2, 1);
static R2: Ring = Ring(&R1, 2);
static BYTES: [u8; 2] = [1, 2];
fn main() -> u8 {
  say(K); show(&NEG); show(&L); show(&L); show(&A.a); show(&A.b); show(&A.c); show(&A.d[2]); show(&A.f);
  say(F(3)); say(R1.0.0.1); say(R1.0.1); show(&BYTES);
  say(match 28u32 { K => 1, _ => 2 }); 0 }
