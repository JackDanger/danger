// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

//! Copies and fills of each size, at distances on both sides of the widest step, and values that
//! shared code moves in place.

use std::hint::black_box;
use std::ptr;

const ROOM: usize = 420;
const MIDDLE: usize = 60;

fn numbered() -> [u8; ROOM] {
    let mut bytes = [0; ROOM];
    for index in 0..ROOM {
        bytes[index] = (index % 251) as u8;
    }
    bytes
}

fn copies_well(to: usize, size: usize) -> bool {
    let old = numbered();
    let mut bytes = numbered();
    let first = bytes.as_mut_ptr();
    unsafe { ptr::copy(first.add(MIDDLE), first.add(to), black_box(size)) };
    is_copied(&old, &bytes, to, size)
}

/// The compiler knows the size.
fn shifts_well<const SIZE: usize>() -> bool {
    [MIDDLE - 1, MIDDLE + 1, MIDDLE + 9].iter().all(|&to| {
        let mut bytes = numbered();
        let first = bytes.as_mut_ptr();
        unsafe { ptr::copy(first.add(MIDDLE), first.add(to), SIZE) };
        is_copied(&numbered(), &bytes, to, SIZE)
    })
}

fn is_copied(old: &[u8; ROOM], bytes: &[u8; ROOM], to: usize, size: usize) -> bool {
    (0..ROOM).all(|at| {
        let from = if to <= at && at < to + size {
            at - to + MIDDLE
        } else {
            at
        };
        bytes[at] == old[from]
    })
}

fn fills_well(size: usize) -> bool {
    let old = numbered();
    let mut bytes = numbered();
    unsafe { bytes.as_mut_ptr().add(3).write_bytes(0xFE, black_box(size)) };
    (0..ROOM).all(|at| bytes[at]
        == if 3 <= at && at < 3 + size {
            0xFE
        } else {
            old[at]
        })
}

#[derive(Clone, Copy)]
enum Either<T> {
    Near(T),
    Far(u8, T),
}

#[inline(never)]
fn flip<T: Copy>(it: &mut Either<T>) {
    match *it {
        Either::Near(value) => *it = Either::Far(1, value),
        Either::Far(_, value) => *it = Either::Near(value),
    }
}

/// Each level has a type of its own, so the deeper ones share their code.
#[inline(never)]
fn flips_well<T: Copy + PartialEq>(value: T, levels: u32) -> bool {
    if levels > 0 {
        return flips_well((value,), levels - 1);
    }
    let mut it = Either::Near(value);
    flip(&mut it);
    let is_far = matches!(it, Either::Far(1, moved) if moved == value);
    flip(&mut it);
    is_far && matches!(it, Either::Near(moved) if moved == value)
}

fn moves_well<const SIZE: usize>() -> bool {
    let mut bytes = [0; SIZE];
    bytes.copy_from_slice(&numbered()[..SIZE]);
    flips_well(bytes, black_box(20))
}

fn main() {
    for to in [0, 28, 29, 59, 60, 61, 91, 92, 120] {
        println!("{to} {}", (0..=300).filter(|size| copies_well(to, *size)).count());
    }
    println!("{}", (0..=300).filter(|size| fills_well(*size)).count());
    let short = [moves_well::<3>(), moves_well::<9>(), moves_well::<17>(), moves_well::<33>()];
    let long = [moves_well::<65>(), moves_well::<130>(), moves_well::<260>(), moves_well::<ROOM>()];
    println!("{short:?} {long:?}");
    let short = [shifts_well::<0>(), shifts_well::<7>(), shifts_well::<16>(), shifts_well::<23>()];
    let long = [shifts_well::<63>(), shifts_well::<64>(), shifts_well::<65>()];
    println!("{short:?} {long:?}");
}
