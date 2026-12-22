// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A value keeps its bytes when it is copied into the frame and out, whatever its size.

use std::hint::black_box;

fn sum(bytes: &[u8]) -> u32 {
    let mut sum = 0u32;
    for byte in bytes {
        sum = sum.wrapping_mul(31).wrapping_add(*byte as u32);
    }
    sum
}

#[inline(never)]
fn through_frame<const N: usize>(heap: &mut Vec<[u8; N]>) -> u32 {
    let mut first = heap[0];
    let second = heap[1];
    first[N / 2] ^= 0x55;
    first[N - 1] = second[0];
    heap[0] = second;
    heap[1] = first;
    let same = heap[1];
    heap[1] = same;
    sum(&heap[0]) ^ sum(&heap[1]).rotate_left(7)
}

fn sized<const N: usize>() {
    let (mut first, mut second) = ([0u8; N], [0u8; N]);
    for index in 0..N {
        first[index] = (index * 3 + 1) as u8;
        second[index] = (200 - index) as u8;
    }
    let mut heap = vec![first, second];
    print!("{} ", through_frame(black_box(&mut heap)));
}

#[inline(never)]
fn short<const N: usize>(source: &[u8]) -> u32 {
    let mut room = [9u8; 16];
    room[1..1 + N].copy_from_slice(&source[2..2 + N]);
    sum(&room)
}

#[derive(Clone, Copy)]
struct Mixed {
    tag: u8,
    words: [u64; 4],
    ratio: f64,
    last: u16,
}

#[inline(never)]
fn changed(mut it: Mixed, rounds: u64) -> Mixed {
    for round in 0..rounds {
        it.words[3] += it.words[0] ^ round;
        it.ratio *= 1.5;
        it.last += it.tag as u16;
    }
    it
}

fn main() {
    sized::<33>();
    sized::<40>();
    sized::<47>();
    sized::<48>();
    sized::<63>();
    sized::<64>();
    sized::<65>();
    println!();
    let source: Vec<u8> = (10..40).collect();
    let source = black_box(source.as_slice());
    println!("{} {} {}", short::<0>(source), short::<1>(source), short::<3>(source));
    println!("{} {} {}", short::<8>(source), short::<11>(source), short::<15>(source));
    let it = Mixed {
        tag: 3,
        words: [5, 6, 7, 8],
        ratio: 2.0,
        last: 1,
    };
    let it = changed(black_box(it), 4);
    println!("{} {:?} {} {}", it.tag, it.words, it.ratio, it.last);
}
