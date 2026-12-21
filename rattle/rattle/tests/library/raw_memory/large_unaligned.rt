// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

//! A large value that is read at any address is a copy, whatever is written there later.

use std::hint::black_box;

#[derive(Clone, Copy, Debug)]
struct Record {
    id: u64,
    parts: [u16; 13],
    last: u8,
}

fn numbered(count: usize) -> Vec<u8> {
    (0..count)
        .map(|index| (index * 7 + index / 256) as u8)
        .collect()
}

fn sum(bytes: &[u8]) -> u64 {
    bytes.iter().fold(
        0,
        |total, &byte| total.wrapping_mul(31).wrapping_add(byte as u64),
    )
}

#[inline(never)]
fn read_then_clear<const N: usize>(bytes: &mut [u8], at: usize) -> [u8; N] {
    let read = unsafe { bytes.as_ptr().add(at).cast::<[u8; N]>().read_unaligned() };
    bytes[at] = 0;
    bytes[at + N - 1] = 0;
    read
}

#[inline(never)]
fn move_within<const N: usize>(bytes: &mut [u8], from: usize, to: usize) {
    let start = bytes.as_mut_ptr();
    unsafe {
        let read = start.add(from).cast::<[u8; N]>().read_unaligned();
        start.add(to).cast::<[u8; N]>().write_unaligned(read);
    }
}

#[inline(never)]
fn ends_of_rows<const N: usize>(bytes: &mut [u8]) -> u64 {
    let (mut total, mut at) = (0u64, 1);
    while at + 8 * N <= bytes.len() {
        let row = unsafe { bytes.as_ptr().add(at).cast::<[u64; N]>().read_unaligned() };
        bytes[at] = 1;
        total = total.wrapping_mul(3) ^ row[0] ^ row[N - 1];
        at += 8 * N;
    }
    total
}

#[inline(never)]
fn exchange(bytes: &mut [u8], at: usize, new: Record) -> Record {
    let place = bytes[at..at + size_of::<Record>()]
        .as_mut_ptr()
        .cast::<Record>();
    unsafe {
        let old = place.read_unaligned();
        place.write_unaligned(new);
        old
    }
}

fn sized<const N: usize>() {
    let mut bytes = numbered(3 * N);
    let read = read_then_clear::<N>(&mut bytes, black_box(3));
    move_within::<N>(&mut bytes, black_box(1), black_box(6));
    let forward = sum(&bytes);
    move_within::<N>(&mut bytes, black_box(9), black_box(2));
    println!("{N}: {} {forward} {}", sum(&read), sum(&bytes));
}

fn main() {
    sized::<32>();
    sized::<33>();
    sized::<40>();
    sized::<64>();
    sized::<65>();
    sized::<256>();
    sized::<257>();
    sized::<1000>();

    let mut bytes = numbered(2000);
    println!("{} {}", ends_of_rows::<5>(&mut bytes), ends_of_rows::<40>(&mut bytes));

    let record = |id| Record {
        id,
        parts: [id as u16; 13],
        last: id as u8 + 1,
    };
    let mut room = [0u8; 64];
    unsafe {
        room.as_mut_ptr()
            .add(5)
            .cast::<Record>()
            .write_unaligned(record(1))
    };
    let (first, second) = (
        exchange(&mut room, 5, record(2)),
        exchange(&mut room, 5, record(3)),
    );
    println!("{first:?} {} {:?} {}", second.id, second.parts, second.last);
}
