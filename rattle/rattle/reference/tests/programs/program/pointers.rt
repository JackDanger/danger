// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= 00001 00001 00001 00004 50005 00005 50002 00006 00001 00007 00012 00003 returns 0

mod base; use base::*;
fn none() -> u32 { say(1); 4 }
fn one(a: Loud) -> u32 { a.0 }
fn three(a: u8, b: Loud, c: (u32, bool)) -> u32 { a as u32 + b.0 + c.0 }
fn go<F: FnOnce(u8, Loud, (u32, bool)) -> u32>(f: F) -> u32 { f(1, Loud(2), (3, true)) }
fn main() -> u8 { twice(none); once(true, none); say(apply(Loud(5), one)); say(go(three)); say(apply(7u32, pass::<u32>)); apply(&3u8, <u8 as Show>::show); 0 }
