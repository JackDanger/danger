// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the contracts don't say of large blocks: that a freed one is used again, at another type and size
//! and by another thread, unless it is too small or too large.

const MIB: usize = 1048576;

fn address<T>(vector: &Vec<T>) -> usize {
    vector.as_ptr().addr()
}

fn churn(seed: usize) {
    for round in 0..40 {
        let len = MIB / 4 + (seed + round * 37) % 64 * 65536;
        let own = vec![seed as u64; len / 8];
        let zeros = Vec::<u64>::zeroed(len / 8);
        assert!(zeros.iter().step_by(512).all(|word| *word == 0));
        assert!(own.iter().all(|word| *word == seed as u64));
    }
}

/// How many of `count` freed blocks come back as zeroed ones.
fn cleared(len: usize, count: usize) -> usize {
    let freed: Vec<Vec<u8>> = (0..count).map(|_| vec![1u8; len]).collect();
    let addresses: Vec<usize> = freed.iter().map(|it| address(it)).collect();
    drop(freed);

    let zeros: Vec<Vec<u8>> = (0..count).map(|_| Vec::zeroed(len)).collect();
    assert!(zeros.iter().all(|it| it.iter().all(|byte| *byte == 0)));
    zeros.iter().filter(|it| addresses.contains(&address(it))).count()
}

fn main() -> u8 {
    let first = vec![1u8; 3 * MIB];
    let at = address(&first);
    std::thread::spawn(move || drop(first)).join();

    let larger = Vec::<u8>::with_capacity(3 * MIB + MIB / 2);
    let much_smaller = Vec::<u8>::with_capacity(MIB);
    assert!(address(&larger) != at && address(&much_smaller) != at);

    let words = Vec::<u64>::with_capacity(MIB / 4);
    assert!(address(&words) == at);

    assert!(cleared(MIB, 8) == 8 && cleared(5 * MIB, 1) == 0);

    let other = std::thread::spawn(|| churn(1));
    churn(2);
    other.join();
    0
}
