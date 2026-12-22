// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::mem::{align_of, size_of};
use std::sync::atomic::Ordering::{AcqRel, Acquire, Relaxed, Release, SeqCst};
use std::sync::atomic::*;

/// Works on the middle one of three, to show that its neighbors don't change.
macro_rules! each_width {
    ($($name:ident: $A:ident, $T:ident;)*) => {$(
        fn $name() {
            let mut three = [$A::new(1), Atomic::<$T>::new($T::MAX), $A::new(3)];
            let middle = &three[1];
            let found = [
                middle.fetch_add(2, SeqCst),
                middle.fetch_sub(3, Relaxed),
                middle.fetch_nand(6, AcqRel),
                middle.fetch_max(5, Relaxed),
                middle.swap($T::MIN, Release),
            ];
            let refused = middle.compare_exchange(7, 8, AcqRel, Acquire);
            middle.store(!0, SeqCst);
            let apart = middle.as_ptr().addr().wrapping_sub(three[0].as_ptr().addr());
            *three[1].get_mut() ^= 1;
            println!("{} {} {apart} {found:?} {refused:?} {three:?}", size_of::<$A>(), align_of::<$A>());
        }
    )*};
}

each_width! {
    of_u8: AtomicU8, u8;
    of_u16: AtomicU16, u16;
    of_u32: AtomicU32, u32;
    of_u64: AtomicU64, u64;
    of_usize: AtomicUsize, usize;
    of_i8: AtomicI8, i8;
    of_i16: AtomicI16, i16;
    of_i32: AtomicI32, i32;
    of_i64: AtomicI64, i64;
    of_isize: AtomicIsize, isize;
}

fn main() {
    of_u8();
    of_u16();
    of_u32();
    of_u64();
    of_usize();
    of_i8();
    of_i16();
    of_i32();
    of_i64();
    of_isize();

    let flag = AtomicBool::new(true);
    let found = [flag.fetch_nand(true, SeqCst), flag.fetch_not(Relaxed), flag.swap(false, AcqRel)];
    println!("{} {} {found:?} {}", size_of::<AtomicBool>(), size_of::<Option<AtomicBool>>(), flag.into_inner());
    let mut pointer = AtomicPtr::<u8>::default();
    println!("{} {}", pointer.load(Acquire).is_null(), pointer.get_mut().is_null());
}
