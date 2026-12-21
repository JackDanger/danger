//===-- Generic implementation of memory function building blocks ---------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
// Modified by Anthropic, 2026-12-14

//! Copies, fills and comparisons of memory. They replace musl's, which go by bytes or start slowly.
//! antt's kernel calls them, so they are trusted.
//!
//! Short lengths take two overlapping accesses, one from each end. An empty `asm!` in a loop keeps the
//! optimizer from turning it into a call of the function that it is in. Offsets stay within the length, so
//! their arithmetic wraps and has no check.

// Their pointers are to bytes, where that lint expects `c_void`.
#![allow(suspicious_runtime_symbol_definitions)]

use std::arch::asm;
use std::arch::x86_64::__m128i;
use std::arch::x86_64::_mm_cmpeq_epi8;
use std::arch::x86_64::_mm_movemask_epi8;
use std::arch::x86_64::_mm_set1_epi8;

/// From this length on, the processor's own string instructions are the faster way.
const LONG: usize = 2048;

type Pair = (__m128i, __m128i);
type Block = (Pair, Pair);

#[inline(always)]
unsafe fn load<T>(from: *const u8, offset: usize) -> T {
    unsafe { from.add(offset).cast::<T>().read_unaligned() }
}

#[inline(always)]
unsafe fn store<T>(to: *mut u8, offset: usize, value: T) {
    unsafe { to.add(offset).cast::<T>().write_unaligned(value) }
}

/// For a length from one to two times `T`'s. It reads everything first, so the ranges may overlap.
#[inline(always)]
unsafe fn copy_ends<T>(to: *mut u8, from: *const u8, len: usize) {
    unsafe {
        let last = len.wrapping_sub(size_of::<T>());
        let (head, tail) = (load::<T>(from, 0), load::<T>(from, last));
        store(to, 0, head);
        store(to, last, tail);
    }
}

/// For a length up to two blocks. The ranges may overlap.
#[inline(always)]
unsafe fn copy_short(to: *mut u8, from: *const u8, len: usize) {
    unsafe {
        match len {
            0 => {}
            1 => copy_ends::<u8>(to, from, len),
            2..4 => copy_ends::<u16>(to, from, len),
            4..8 => copy_ends::<u32>(to, from, len),
            8..=16 => copy_ends::<u64>(to, from, len),
            17..=32 => copy_ends::<__m128i>(to, from, len),
            33..=64 => copy_ends::<Pair>(to, from, len),
            _ => copy_ends::<Block>(to, from, len),
        }
    }
}

/// For more than a block, where the target doesn't start inside the source.
#[inline(always)]
unsafe fn copy_up(to: *mut u8, from: *const u8, len: usize) {
    unsafe {
        let last = len.wrapping_sub(size_of::<Block>());
        let tail = load::<Block>(from, last);
        let mut offset = 0usize;
        while offset < last {
            store(to, offset, load::<Block>(from, offset));
            offset = offset.wrapping_add(size_of::<Block>());
            asm!("", options(nostack, preserves_flags));
        }
        store(to, last, tail);
    }
}

/// For more than a block, where the source doesn't start inside the target.
#[inline(always)]
unsafe fn copy_down(to: *mut u8, from: *const u8, len: usize) {
    unsafe {
        let head = load::<Block>(from, 0);
        let mut end = len;
        while end > size_of::<Block>() {
            end = end.wrapping_sub(size_of::<Block>());
            store(to, end, load::<Block>(from, end));
            asm!("", options(nostack, preserves_flags));
        }
        store(to, 0, head);
    }
}

#[inline(always)]
unsafe fn copy_long(to: *mut u8, from: *const u8, len: usize) {
    unsafe {
        asm!(
            "rep movsb",
            inout("rcx") len => _,
            inout("rdi") to => _,
            inout("rsi") from => _,
            options(nostack, preserves_flags),
        );
    }
}

#[cfg_attr(not(test), unsafe(no_mangle))]
pub unsafe extern "C" fn memcpy(to: *mut u8, from: *const u8, len: usize) -> *mut u8 {
    unsafe {
        if len <= 2 * size_of::<Block>() {
            copy_short(to, from, len);
        } else if len < LONG {
            copy_up(to, from, len);
        } else {
            copy_long(to, from, len);
        }
    }
    to
}

#[cfg_attr(not(test), unsafe(no_mangle))]
pub unsafe extern "C" fn memmove(to: *mut u8, from: *const u8, len: usize) -> *mut u8 {
    unsafe {
        if len <= 2 * size_of::<Block>() {
            copy_short(to, from, len);
        } else if to.addr().wrapping_sub(from.addr()) < len {
            copy_down(to, from, len);
        } else if len < LONG || from.addr().wrapping_sub(to.addr()) < len {
            copy_up(to, from, len);
        } else {
            copy_long(to, from, len);
        }
    }
    to
}

#[inline(always)]
unsafe fn fill_ends<T: Copy>(to: *mut u8, value: T, len: usize) {
    unsafe {
        store(to, 0, value);
        store(to, len.wrapping_sub(size_of::<T>()), value);
    }
}

#[cfg_attr(not(test), unsafe(no_mangle))]
pub unsafe extern "C" fn memset(to: *mut u8, value: i32, len: usize) -> *mut u8 {
    let word = u64::from(value as u8).wrapping_mul(0x0101_0101_0101_0101);
    unsafe {
        let lanes = _mm_set1_epi8(value as i8);
        match len {
            0 => {}
            1 => fill_ends(to, word as u8, len),
            2..4 => fill_ends(to, word as u16, len),
            4..8 => fill_ends(to, word as u32, len),
            8..=16 => fill_ends(to, word, len),
            17..=32 => fill_ends(to, lanes, len),
            33..=64 => fill_ends(to, (lanes, lanes), len),
            65..LONG => {
                let last = len.wrapping_sub(size_of::<Block>());
                let block = ((lanes, lanes), (lanes, lanes));
                let mut offset = 0usize;
                while offset < last {
                    store(to, offset, block);
                    offset = offset.wrapping_add(size_of::<Block>());
                    asm!("", options(nostack, preserves_flags));
                }
                store(to, last, block);
            }
            _ => asm!(
                "rep stosb",
                inout("rcx") len => _,
                inout("rdi") to => _,
                in("al") value as u8,
                options(nostack, preserves_flags),
            ),
        }
    }
    to
}

/// A bit for each of the 16 bytes at this offset that differ.
#[inline(always)]
unsafe fn differing(left: *const u8, right: *const u8, offset: usize) -> u32 {
    unsafe {
        let equal = _mm_cmpeq_epi8(load(left, offset), load(right, offset));
        !(_mm_movemask_epi8(equal) as u32) & 0xffff
    }
}

/// For a length up to 16: the first and the last bytes, as numbers whose order is that of the bytes.
#[inline(always)]
unsafe fn ends(from: *const u8, len: usize) -> (u64, u64) {
    unsafe {
        match len {
            0 => (0, 0),
            1 => (load::<u8>(from, 0).into(), 0),
            2..4 => (
                u16::from_be(load(from, 0)).into(),
                u16::from_be(load(from, len.wrapping_sub(2))).into(),
            ),
            4..8 => (
                u32::from_be(load(from, 0)).into(),
                u32::from_be(load(from, len.wrapping_sub(4))).into(),
            ),
            _ => (
                u64::from_be(load(from, 0)),
                u64::from_be(load(from, len.wrapping_sub(8))),
            ),
        }
    }
}

#[cfg_attr(not(test), unsafe(no_mangle))]
pub unsafe extern "C" fn memcmp(left: *const u8, right: *const u8, len: usize) -> i32 {
    unsafe {
        if len <= 16 {
            let ((a, b), (c, d)) = (ends(left, len), ends(right, len));
            let (first, second) = if a != c { (a, c) } else { (b, d) };
            return i32::from(first > second).wrapping_sub(i32::from(first < second));
        }

        let last = len.wrapping_sub(16);
        let mut offset = 0usize;
        loop {
            let found = differing(left, right, offset);
            if found != 0 {
                let at = offset.wrapping_add(found.trailing_zeros() as usize);
                let (a, b) = (load::<u8>(left, at), load::<u8>(right, at));
                return i32::from(a).wrapping_sub(i32::from(b));
            }
            if offset == last {
                return 0;
            }
            offset = last.min(offset.wrapping_add(16));
        }
    }
}

#[cfg_attr(not(test), unsafe(no_mangle))]
pub unsafe extern "C" fn bcmp(left: *const u8, right: *const u8, len: usize) -> i32 {
    unsafe { memcmp(left, right, len) }
}

#[cfg(test)]
#[path = "memory/tests.rs"]
mod tests;
