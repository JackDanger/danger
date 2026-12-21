// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

pub fn insert_merges(x: u8, is_asked: bool, ask: fn() -> u64) -> u64 {
    let key = if is_asked {
        ask()
    } else {
        match x {
            0 => 3,
            1 => 5,
            2 => 7,
            3 => 9,
            4 => 11,
            _ => 1,
        }
    };
    key ^ ask()
}

pub fn part_returns(x: u64, low: fn(u64) -> u64, high: fn(u64) -> u64) -> u64 {
    if x < 5 { low(x) } else { high(x) }
}

pub fn insert_exits(words: &[u64], key: u64) -> usize {
    let mut at = 0;
    while at < words.len() {
        if words[at] == key {
            return at;
        }
        at += 1;
    }
    usize::MAX
}

pub fn sink_lines(x: u64, kind: u64, call: fn(u64) -> u64) -> u64 {
    let ones = x.count_ones() as u64;
    let key = if kind == 0 {
        call(1);
        ones
    } else {
        call(2)
    };
    key ^ call(3)
}

pub fn gather_exits(bytes: &[u8], call: fn(u64) -> u64) -> u64 {
    let mut last = 1;
    for &byte in bytes {
        if byte >= b'0' && byte <= b'9' {
            last = call(last);
        }
    }
    last
}

pub fn rotate_tests(bytes: &[u8], most: usize) -> usize {
    let mut at = 0;
    while at < most && bytes[at] != 0 {
        at += 1;
    }
    at
}

pub fn part_maps(words: &mut [u32], key: u32) {
    for word in words {
        *word = if *word < 10 || *word == key {
            *word ^ key
        } else {
            *word >> 1
        };
    }
}

pub fn part_folds(rows: &[[f32; 4]], call: fn(f32)) {
    for row in rows {
        let mut most = row[0];
        for at in 1..4 {
            most = most.max(row[at]);
        }
        call(most);
    }
}
