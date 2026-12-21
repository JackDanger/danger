// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use core::sync::atomic::{AtomicU64, Ordering};

macro_rules! turn {
    ($($a:ident $b:ident)*) => {
        $($a = $a.rotate_left(5) ^ $b;)*
    };
}

macro_rules! fold {
    ($table:ident; $($by:literal)*) => {
        $(
            $table[20 + $by] ^= $table[40 - $by].rotate_left($by);
            $table[21 + $by] ^= $table[42 - $by].rotate_left($by);
            $table[22 + $by] ^= $table[44 - $by].rotate_left($by);
            $table[23 + $by] ^= $table[46 - $by].rotate_left($by);
            $table[24 + $by] ^= $table[48 - $by].rotate_left($by);
            $table[25 + $by] ^= $table[50 - $by].rotate_left($by);
            $table[26 + $by] ^= $table[52 - $by].rotate_left($by);
            $table[27 + $by] ^= $table[54 - $by].rotate_left($by);
        )*
    };
}

pub fn spread(call: fn(&mut [u64; 128]), turns: u64, from: &[u64; 10]) -> [u64; 10] {
    let mut table = [0; 128];
    let [
        mut a,
        mut b,
        mut c,
        mut d,
        mut e,
        mut f,
        mut g,
        mut h,
        mut i,
        mut j,
    ] = *from;
    for word in 0..turns {
        table[0] = word;
        turn!(a b b c c d d e e f f g g h h i i j j a);
        call(&mut table);
    }
    [a, b, c, d, e, f, g, h, i, j]
}

pub fn base(call: fn(&mut [u64; 64]), word: u64) {
    let mut table = [word; 64];
    call(&mut table);
    fold!(table; 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20);
    call(&mut table);
}

pub fn aimed(cells: &[AtomicU64; 4], turns: u64, call: fn(u64) -> u64) -> u64 {
    let mut sum = 0;
    for turn in 0..turns {
        sum ^= cells[1].load(Ordering::Acquire) ^ call(turn);
    }
    sum
}
