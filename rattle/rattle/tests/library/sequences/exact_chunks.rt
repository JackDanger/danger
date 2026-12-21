// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

fn mix(sum: &mut u64, items: &[u32]) {
    *sum = sum.wrapping_mul(131).wrapping_add(items.len() as u64);
    for item in items {
        *sum = sum.wrapping_mul(31).wrapping_add(*item as u64);
    }
}

/// Takes chunks from alternating ends, and checks the count at each step.
fn both_ends<'a, I: DoubleEndedIterator<Item = &'a [u32]> + ExactSizeIterator>(mut chunks: I, sum: &mut u64) {
    let mut left = chunks.len();
    let mut from_front = true;
    while let Some(chunk) = if from_front { chunks.next() } else { chunks.next_back() } {
        mix(sum, chunk);
        left -= 1;
        assert_eq!(left, chunks.len());
        from_front = !from_front;
    }
    assert!(left == 0 && chunks.next().is_none() && chunks.next_back().is_none());
}

fn mark<'a, I: DoubleEndedIterator<Item = &'a mut [u32]> + ExactSizeIterator>(mut chunks: I) {
    let mut turn = chunks.len() as u32;
    while let Some(chunk) = if turn % 3 == 0 { chunks.next_back() } else { chunks.next() } {
        chunk[0] += turn * 100;
        turn += 1;
    }
}

#[inline(never)]
fn pairs(items: &[u32]) -> u32 {
    let mut sum = 0;
    for pair in items.chunks_exact(2) {
        sum ^= pair[0] & pair[1];
    }
    sum
}

#[inline(never)]
fn exchange(into: &mut [u32], from: &[u32]) {
    for (target, source) in into.chunks_exact_mut(2).zip(from.chunks_exact(2)) {
        target[0] = source[1];
        target[1] = source[0];
    }
}

fn main() {
    let all: Vec<u32> = (0..70u32).map(|n| n.wrapping_mul(2654435761) >> 20).collect();
    for size in [1, 2, 3, 4, 7, 8, 69, 70, 71, usize::MAX] {
        let mut sum = 0;
        for len in 0..=70 {
            let items = &all[..len];
            both_ends(items.chunks_exact(size), &mut sum);
            both_ends(items.rchunks_exact(size), &mut sum);
            both_ends(items.rchunks(size), &mut sum);
            mix(&mut sum, items.chunks_exact(size).remainder());
            mix(&mut sum, items.rchunks_exact(size).remainder());

            let mut copy = items.to_vec();
            mark(copy.chunks_exact_mut(size));
            mark(copy.rchunks_exact_mut(size));
            mark(copy.rchunks_mut(size));
            copy.chunks_exact_mut(size).into_remainder().fill(7);
            mix(&mut sum, &copy);
        }
        println!("{size}: {sum}");
    }

    let mut sum = 0;
    for len in 0..=70 {
        let mut copy = vec![1; len];
        exchange(&mut copy, &all[70 - len..]);
        mix(&mut sum, &copy);
        mix(&mut sum, &[pairs(&all[..len])]);
    }
    println!("{sum}");

    let mut chunks = [(); 7].chunks_exact(3);
    let first = chunks.next();
    println!("{first:?} {:?} {:?}", chunks.clone().collect::<Vec<_>>(), chunks.remainder());
}
