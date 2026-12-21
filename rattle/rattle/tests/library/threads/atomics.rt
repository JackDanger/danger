// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::sync::atomic::Ordering::{AcqRel, Acquire, Relaxed, Release, SeqCst};
use std::sync::atomic::*;

macro_rules! exercise {
    ($($Atomic:ident $T:ident),*) => {$({
        let edges: [$T; 6] = [0, 1, 37, $T::MAX, $T::MIN, !5];
        let mut digest: u64 = 0;
        for first in edges {
            for second in edges {
                let it = $Atomic::new(first);
                let seen = [
                    it.fetch_add(second, Relaxed),
                    it.fetch_xor(first, AcqRel),
                    it.fetch_sub(second, SeqCst),
                    it.fetch_max(second, Acquire),
                    it.fetch_nand(first, Release),
                    it.fetch_min(second, Relaxed),
                    it.fetch_or(6, SeqCst),
                    it.fetch_and(second, Relaxed),
                    it.compare_exchange(second, 9, SeqCst, Relaxed).unwrap_or(3),
                    it.swap(first, AcqRel),
                    it.fetch_update(SeqCst, SeqCst, |old| old.checked_add(second)).unwrap_or(4),
                    it.into_inner(),
                ];
                for value in seen {
                    digest = digest.wrapping_mul(31).wrapping_add(value as u64);
                }
            }
        }
        let it = $Atomic::default();
        it.store($T::MAX, Release);
        it.fetch_add(1, Relaxed);
        println!("{digest} {:?} {it:?}", it.compare_exchange($T::MIN, 7, AcqRel, SeqCst));
    })*};
}

static IS_SET: AtomicBool = AtomicBool::new(true);
static BALANCE: AtomicI16 = AtomicI16::new(-3);
static BITS: AtomicU32 = AtomicU32::new(1);

fn main() {
    exercise!(AtomicU8 u8, AtomicU16 u16, AtomicU32 u32, AtomicU64 u64, AtomicUsize usize);
    exercise!(AtomicI8 i8, AtomicI16 i16, AtomicI32 i32, AtomicI64 i64, AtomicIsize isize);

    let before = [IS_SET.fetch_nand(true, SeqCst), IS_SET.fetch_or(true, SeqCst), IS_SET.fetch_not(SeqCst)];
    println!("{before:?} {:?} {IS_SET:?} {SeqCst:?}", IS_SET.compare_exchange(true, false, SeqCst, SeqCst));

    std::thread::scope(|scope| {
        for bit in 1..4 {
            scope.spawn(move || {
                for _ in 0..21 {
                    BALANCE.fetch_add(1000, Relaxed);
                    BITS.fetch_xor(1 << bit, Relaxed);
                }
            });
        }
    });
    println!("{BALANCE:?} {BITS:?}");
}
