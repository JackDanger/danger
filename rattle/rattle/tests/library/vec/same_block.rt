// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::alloc::{Layout, alloc, dealloc, realloc};

/// Grows three vectors in turn by one element, so that one which overran its block would spoil another.
fn grow_in_turn<T: Copy>(
    len: usize,
    make: impl Fn(usize) -> T,
    read: impl Fn(T) -> usize,
) -> (bool, bool) {
    let mut vectors: Vec<Vec<T>> = vec![Vec::new(), Vec::new(), Vec::new()];
    let mut moves = 0;
    for index in 0..len {
        for (which, vector) in vectors.iter_mut().enumerate() {
            let before = vector.as_ptr();
            vector.reserve_exact(1);
            if vector.as_ptr() != before {
                moves += 1;
            }
            vector.push(make(index + which));
        }
    }
    let is_intact = vectors.iter().enumerate().all(|(which, vector)| {
        vector
            .iter()
            .enumerate()
            .all(|(index, item)| read(*item) == (index + which) % 256)
    });
    (is_intact, moves * 2 < 3 * len)
}

/// The same with blocks that don't start where the heap's do.
fn grow_aligned(len: usize, align: usize) -> bool {
    let layout = |size| Layout::from_size_align(size, align).unwrap();
    unsafe {
        let mut blocks = [alloc(layout(1)), alloc(layout(1)), alloc(layout(1))];
        for size in 1..len {
            for (which, block) in blocks.iter_mut().enumerate() {
                block.add(size - 1).write((size + which) as u8);
                *block = realloc(*block, layout(size), size + 1);
            }
        }
        let mut is_intact = true;
        for (which, block) in blocks.into_iter().enumerate() {
            is_intact &= block as usize % align == 0;
            is_intact &= (1..len).all(|size| block.add(size - 1).read() == (size + which) as u8);
            dealloc(block, layout(len));
        }
        is_intact
    }
}

/// Shrinks by steps from a block with pages of its own down to nothing.
fn shrink_by_steps(len: usize, divisor: usize) -> (usize, bool) {
    let mut vector: Vec<u32> = (0..len as u32).collect();
    let (mut steps, mut is_intact) = (0, true);
    while !vector.is_empty() {
        vector.truncate(vector.len() - 1 - vector.len() / divisor);
        vector.shrink_to_fit();
        let other = vec![!0u32; vector.len() / 2];
        is_intact &= vector.capacity() == vector.len() && other.iter().all(|item| *item == !0);
        is_intact &= vector
            .iter()
            .enumerate()
            .all(|(index, item)| *item as usize == index);
        steps += 1;
    }
    (steps, is_intact)
}

fn shrink_aligned(align: usize) -> bool {
    let layout = |size| Layout::from_size_align(size, align).unwrap();
    unsafe {
        let mut size = 3_000_000;
        let mut block = alloc(layout(size));
        block.write(7);
        let mut is_intact = true;
        for smaller in [
            2_999_999, 2_000_000, 300_000, 258_048, 200_000, 5000, 4999, 100, 1,
        ] {
            block.add(smaller - 1).write(7);
            block = realloc(block, layout(size), smaller);
            size = smaller;
            is_intact &= block as usize % align == 0
                && block.read() == 7
                && block.add(size - 1).read() == 7;
        }
        dealloc(block, layout(size));
        is_intact
    }
}

fn main() {
    println!("{:?} {:?} {:?}", shrink_by_steps(500000, 2), shrink_by_steps(300000, 20), shrink_by_steps(300, 1000));
    println!("{} {} {}", shrink_aligned(1), shrink_aligned(64), shrink_aligned(1 << 16));
    println!("{:?}", grow_in_turn(3000, |number| number as u8, |byte| byte as usize));
    println!("{:?}", grow_in_turn(40000, |number| number as u64 % 256, |word| word as usize));
    println!("{} {} {}", grow_aligned(3000, 32), grow_aligned(3000, 256), grow_aligned(20000, 4096));
}
