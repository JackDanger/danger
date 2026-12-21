// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= 00007 00012 00010 00009 returns 0

mod base; use base::*;

#[unsafe(defines(declared::Token))]
type add = u8;

#[unsafe(defines(declared::add))]
fn add(x: u32, y: u32) -> u32 { apply(x, |it: u32| it + y) }

#[unsafe(defines(declared::read))]
unsafe fn add(at: *const u32) -> u32 { unsafe { *at } }

fn add(a: u32, b: u32) -> u32 { a * b }

fn main() -> u8 {
    let pointer = declared::read;
    say(declared::add(3, 4)); say(add(3, 4)); say(declared::twice(5)); say(unsafe { pointer(&9) });
    0
}
