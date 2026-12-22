// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= returns 0

use core::cell::UnsafeCell;
use core::mem::MaybeUninit;

#[derive(Clone, Copy)]
struct Small(u8);

impl Small {
    const fn get(&self) -> u8 {
        self.0
    }
}

const COUNTED: [u8; 3] = {
    let mut all = [0u8; 3];
    let mut index = 0;
    while index < 3 {
        all[index] = Small(index as u8 + 1).get();
        index += 1;
    }
    all
};

#[derive(Drop)]
struct Owned(u64);

const OWNED: Owned = Owned(7);
const PAIR: (u64, u64) = (3, 4);
const ROW: [u64; 2] = [5, 6];
const BUILT: &[u8; 2] = &{
    let first = 8;
    [first, 9]
};

fn owned() -> &'static Owned {
    &OWNED
}

fn fields() -> &'static [u64] {
    &[PAIR.0, PAIR.1]
}

fn elements() -> &'static [u64] {
    &[ROW[1], ROW[0]]
}

const ROOM: MaybeUninit<UnsafeCell<u64>> = MaybeUninit::uninit();

/// Each call has a cell of its own, so this returns its argument.
fn through_a_cell(depth: u64) -> u64 {
    let room = &ROOM;
    let cell = room.as_ptr() as *mut u64;
    unsafe { *cell = depth };
    if depth > 0 {
        through_a_cell(depth - 1);
    }
    unsafe { *cell }
}

fn overwrite(value: u64) -> u64 {
    let all = [value; 32];
    all[3]
}

fn main() -> u8 {
    let (one, two, three) = (owned(), fields(), elements());
    overwrite(99);

    let holds = [
        COUNTED[2] == 3,
        one.0 == 7,
        two[0] == 3,
        three[0] == 6,
        BUILT[0] == 8,
        through_a_cell(1) == 1,
    ];
    let (mut wrong, mut bit) = (0, 1);
    for it in holds {
        if !it {
            wrong |= bit;
        }
        bit *= 2;
    }
    wrong
}
