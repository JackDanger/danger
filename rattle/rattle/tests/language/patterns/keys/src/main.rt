// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Matches with many keys, tried at each key and beside it.

#![dialect(Rust)]

fn dense(x: u8) -> u32 {
    match x {
        3 => 1,
        4 | 9 => 2,
        5 => 3,
        7 => 4,
        8 | 12 => 5,
        10 => 6,
        _ => 0,
    }
}

fn from_zero(x: u16) -> u32 {
    match x {
        5 => 6,
        4 => 5,
        3 => 4,
        2 => 3,
        1 => 2,
        0 => 1,
        _ => 0,
    }
}

fn sparse(x: u32) -> u32 {
    match x {
        4_000_000_000 => 1,
        7 => 2,
        1_000 => 3,
        65_536 => 4,
        2_147_483_648 => 5,
        99 => 6,
        2_147_483_647 => 7,
        300_000 => 8,
        4_294_967_295 => 9,
        0 => 10,
        _ => 0,
    }
}

fn clustered(x: u64) -> u32 {
    match x {
        0 | 1 | 2 | 3 | 4 | 5 => 1,
        1_000 | 1_002 | 1_004 | 1_006 | 1_008 | 1_010 => 2,
        0x8000_0000 | 0x8000_0001 | 0x8000_0002 | 0x8000_0004 | 0x8000_0005 => 3,
        0xffff_ffff_ffff_fffa | 0xffff_ffff_ffff_fffb | 0xffff_ffff_ffff_fffc => 4,
        0xffff_ffff_ffff_fffd | 0xffff_ffff_ffff_ffff => 5,
        _ => 0,
    }
}

fn signed(x: i64) -> u32 {
    match x {
        -5 => 1,
        -4 => 2,
        -3 => 3,
        -2 => 4,
        -1 => 5,
        0 => 6,
        1 => 7,
        2 => 8,
        3 => 9,
        4 => 10,
        i64::MIN => 11,
        i64::MAX => 12,
        _ => 0,
    }
}

fn narrow_signed(x: i8) -> u32 {
    match x {
        -128 => 1,
        -3 => 2,
        -2 => 3,
        -1 => 4,
        0 => 5,
        1 => 6,
        127 => 7,
        _ => 0,
    }
}

fn long_dense(x: u128) -> u32 {
    match x {
        10 => 1,
        11 => 2,
        12 => 3,
        14 => 4,
        15 => 5,
        16 => 6,
        _ => 0,
    }
}

fn long_sparse(x: u128) -> u32 {
    match x {
        0 => 1,
        0xffff_ffff_ffff_ffff => 2,
        0x1_0000_0000_0000_0000 => 3,
        0x1_0000_0000_0000_0001 => 4,
        0x2_0000_0000_0000_0000 => 5,
        0x2_ffff_ffff_ffff_ffff => 6,
        0x8000_0000_0000_0000_0000_0000_0000_0000 => 7,
        u128::MAX => 8,
        1_000 => 9,
        _ => 0,
    }
}

/// Prints what each value near the given ones matches.
fn show<T: Copy>(name: &str, near: &[u128], narrow: fn(u128) -> T, matches: fn(T) -> u32) {
    print!("{name}:");
    for middle in near {
        for step in 0..5 {
            print!(" {}", matches(narrow(middle.wrapping_add(step).wrapping_sub(2))));
        }
        print!(" |");
    }
    println!();
}

fn main() {
    let wide = 1u128 << 64;
    show("dense", &[0, 3, 8, 13, 255], |x| x as u8, dense);
    show("from zero", &[0, 4, 256, 65_535], |x| x as u16, from_zero);
    show(
        "sparse",
        &[0, 7, 99, 1_000, 65_536, 300_000, 1 << 31, 4_000_000_000],
        |x| x as u32,
        sparse,
    );
    show(
        "clustered",
        &[
            0,
            5,
            1_000,
            1_005,
            1_010,
            1 << 31,
            (1 << 31) + 5,
            1 << 32,
            wide - 5,
        ],
        |x| x as u64,
        clustered,
    );
    show("signed", &[wide - 5, 0, 5, 1 << 63], |x| x as i64, signed);
    show("narrow signed", &[0, 128, 252], |x| x as i8, narrow_signed);
    show(
        "long dense",
        &[0, 10, 15, wide + 10, wide + 15],
        |x| x,
        long_dense,
    );
    show(
        "long sparse",
        &[0, 1_000, wide, 2 * wide, 3 * wide, 1 << 127, wide + 1_000],
        |x| x,
        long_sparse,
    );
}
