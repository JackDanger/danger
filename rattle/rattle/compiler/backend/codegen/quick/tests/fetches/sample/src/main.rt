// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Updates words of each size by `and`, `or` and `xor`, alone and from two threads.
//! This crate stands in for `core`, since no other can name the operations.

#[lang = "prelude"]
mod prelude {}

#[intrinsic = "fetch_and"]
unsafe fn fetch_and<T>(target: *mut T, mask: T) -> T;

#[intrinsic = "fetch_or"]
unsafe fn fetch_or<T>(target: *mut T, mask: T) -> T;

#[intrinsic = "fetch_xor"]
unsafe fn fetch_xor<T>(target: *mut T, mask: T) -> T;

#[intrinsic = "fetch_and_seq_cst"]
unsafe fn fetch_and_seq_cst<T>(target: *mut T, mask: T) -> T;

#[intrinsic = "fetch_or_seq_cst"]
unsafe fn fetch_or_seq_cst<T>(target: *mut T, mask: T) -> T;

#[intrinsic = "fetch_xor_seq_cst"]
unsafe fn fetch_xor_seq_cst<T>(target: *mut T, mask: T) -> T;

#[intrinsic = "atomic_load"]
unsafe fn atomic_load<T>(source: *const T) -> T;

#[intrinsic = "spawn"]
unsafe fn spawn<T>(entry: unsafe fn(*mut T), argument: *mut T, stack_size: u64) -> bool;

#[intrinsic = "spin_loop"]
fn spin_loop();

struct Row<T> {
    before: T,
    own: T,
    after: T,
}

/// Each operation gives the old value, and leaves the words beside its own alone.
macro_rules! agrees {
    ($name:ident, $ty:ty) => {
        #[inline(never)]
        fn $name(first: $ty, mask: $ty, other: $ty) -> bool {
            let mut row = Row { before: other, own: first, after: other };
            let word = &raw mut row.own;
            let second = first & mask;
            let third = second | other;
            let fourth = third ^ mask;
            let fifth = fourth | first;
            let sixth = fifth ^ other;
            let gives_old = unsafe {
                fetch_and(word, mask) == first
                    && fetch_or(word, other) == second
                    && fetch_xor(word, mask) == third
                    && fetch_or_seq_cst(word, first) == fourth
                    && fetch_xor_seq_cst(word, other) == fifth
                    && fetch_and_seq_cst(word, mask) == sixth
            };
            let Row { before, own, after } = row;
            gives_old && own == sixth & mask && before == other && after == other
        }
    };
}

agrees!(on_bool, bool);
agrees!(on_u8, u8);
agrees!(on_i8, i8);
agrees!(on_u16, u16);
agrees!(on_i16, i16);
agrees!(on_u32, u32);
agrees!(on_i32, i32);
agrees!(on_u64, u64);
agrees!(on_i64, i64);
agrees!(on_usize, usize);

const TURNS: u32 = 20001;

const DONE: u16 = 0x8000;

/// An odd number of flips sets the bit, unless the other thread's update loses one.
#[inline(never)]
unsafe fn flip(word: *mut u16, bit: u16) {
    let mut turn = 0;
    while turn < TURNS {
        unsafe { fetch_xor(word, bit) };
        turn += 1;
    }
}

unsafe fn flip_and_tell(word: *mut u16) {
    unsafe { flip(word, 0x100) };
    unsafe { fetch_or(word, DONE) };
}

fn race() -> u16 {
    let mut shared = 0u16;
    let word = &raw mut shared;
    if !unsafe { spawn(flip_and_tell, word, 1 << 16) } {
        return 0;
    }
    unsafe { flip(word, 1) };
    while unsafe { atomic_load(word) } < DONE {
        spin_loop();
    }
    unsafe { fetch_and(word, 0) }
}

/// Gives the number of the first check that fails, or 42.
fn main() -> u8 {
    if !(on_bool(true, false, true) && on_bool(false, true, false) && on_bool(true, true, false)) {
        1
    } else if !(on_u8(0xA5, 0xF1, 0x8E) && on_i8(-91, -15, 0x4E) && on_i8(7, 3, -128)) {
        2
    } else if !(on_u16(0xA5C3, 0xF18F, 0x8E01) && on_i16(-23101, -3697, -2)) {
        3
    } else if !(on_u32(0xA5C3_0FF1, 0xF18F_1234, 0x8E01_8001) && on_i32(-5, -77777, 0x0E01_8001)) {
        4
    } else if !on_u64(0xA5C3_0FF1_7788_99AA, 0xF18F_1234_00FF_FF00, 0x8E01_8001_0000_0001) {
        5
    } else if !(on_i64(-5, -7_777_777_777_777, 1 << 40) && on_usize(!0, 1 << 63, 0xFFFF_0000_FFFF)) {
        6
    } else if race() != 0x8101 {
        7
    } else {
        42
    }
}
