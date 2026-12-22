// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Machine code that borrows vectors and structs where they lie.

#![total]

ghost {
  from RattleAssembly.Mnemonics use at, eax, machine_code, mov, rdi, ret, rsi, vmovdqu, ymm0
};
ghost { from native.List use get_or };
ghost { from std.List use map };

use core::marker::Model;
use core::simd::{f32x8, u32x8};

#[derive(Clone, Copy)]
#[repr(C)]
struct Rays {
    start: f32x8,
    pub thing: u32x8,
    end: f32x8,
}

asm fn note(rays: &mut Rays, thing: &u32x8)
    ensures { rays.new ≡ record rays.old { thing = thing.now } }
    for "x86-64-v3" { machine_code [ vmovdqu ymm0 (at rsi 0), vmovdqu (at rdi 32) ymm0, ret ] }
{
    rays.thing = *thing;
}

#[derive(Clone, Copy)]
struct Count(u32);

impl Model for Count {
    ghost Value = { ℕ };
    ghost Count = { λ n. n };
}

/// The code sees four numbers of 16 bits.
#[derive(Clone, Copy)]
#[repr(C)]
struct Entry {
    key: u16,
    rank: i16,
    count: Count,
}

asm fn second_count(entries: &[Entry; 2]) -> u32
    ensures { result ≡ get_or (map (λ it. it.count) entries.now) 1 0 }
    for "x86-64-v3" { machine_code [ mov eax (at rdi 12), ret ] }
{
    entries[1].count.0
}

fn main() -> u8 {
    let (start, end) = (f32x8::splat(1.0), f32x8::splat(2.0));
    let mut rays = Rays {
        start,
        thing: u32x8::splat(0),
        end,
    };
    note(&mut rays, &u32x8::splat(0x0005_0006));

    let first = Entry {
        key: 1,
        rank: -2,
        count: Count(3),
    };
    let second = Entry {
        count: Count(rays.thing.to_array()[7]),
        ..first
    };
    if second_count(&[first, second]) == 0x0005_0006 {
        7
    } else {
        1
    }
}
