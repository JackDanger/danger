// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use core::sync::atomic::{AtomicU64, Ordering};

macro_rules! mix {
    ($word:expr; $($a:ident $b:ident)*) => { $($a = ($a ^ $word).rotate_left(5) ^ $a.wrapping_mul($b);)* };
}

pub fn sink(bytes: &[u8], most: usize) -> usize {
    let mut at = 0;
    while at < most && bytes[at] != 0 {
        at += 1;
    }
    at
}

pub fn clusters(words: &[u64], from: &[u64; 18]) -> [u64; 18] {
    let [
        mut a,
        mut b,
        mut c,
        mut d,
        mut e,
        mut f,
        mut g,
        mut h,
        mut i,
        ..
    ] = *from;
    let [
        ..,
        mut j,
        mut k,
        mut l,
        mut m,
        mut n,
        mut o,
        mut p,
        mut q,
        mut r,
    ] = *from;
    for &word in words {
        mix!(word; a b b c c d d e e f f g g h h i i j j k k l l m m n n o o p p q q r r a);
    }
    [a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r]
}

pub fn constants(call: fn(u64) -> u64, turns: u64) -> u64 {
    let mut word = 1u64;
    for _ in 0..turns {
        word = call(word.wrapping_mul(0x1e37_79b9_7f4a_7c15));
        word = call(word.wrapping_mul(0x2e37_79b9_7f4a_7c15));
        word = call(word.wrapping_mul(0x3e37_79b9_7f4a_7c15));
        word = call(word.wrapping_mul(0x4e37_79b9_7f4a_7c15));
        word = call(word.wrapping_mul(0x5e37_79b9_7f4a_7c15));
        word = call(word.wrapping_mul(0x6e37_79b9_7f4a_7c15));
        word = call(word.wrapping_mul(0x7e37_79b9_7f4a_7c15));
        word = call(word.wrapping_mul(0x8e37_79b9_7f4a_7c15));
        word = call(word.wrapping_mul(0x9e37_79b9_7f4a_7c15));
    }
    word
}

pub fn sweep(a: u64, b: u64, c: u64, call: fn(u64, u64, u64) -> u64) -> u64 {
    let first = call(a, b, c);
    let second = call(b, a, first);
    call(second, second, first) ^ a
}

pub fn is_rare(words: &[u64], call: fn(u64) -> u64) -> u64 {
    let mut sum = 0u64;
    for &word in words {
        if word == 77 {
            sum = call(sum);
        }
        sum = sum.rotate_left(3) ^ word;
    }
    sum
}

pub fn finds_something(words: &[u64], call: fn(u64) -> u64) -> u64 {
    let mut sum = 0u64;
    for &word in words {
        if word != 0 {
            sum = call(sum);
        }
        sum = sum.rotate_left(3) ^ word;
    }
    sum
}

pub fn may_call_to_trap(words: &[u64], at: usize, a: u64, b: u64, call: fn(u64) -> u64) -> u64 {
    let found = call(a);
    if found == 0 {
        return b;
    }
    words[at] ^ words[at + 1] ^ words[at + 2] ^ words[found as usize] ^ words[a as usize] ^ b
}

pub fn is_in_line(
    cell: &AtomicU64,
    call: fn(u64) -> u64,
    turns: u64,
    a: u64,
    b: u64,
    c: u64,
) -> u64 {
    let (mut x, mut y, mut z) = (a, b, c);
    for _ in 0..turns {
        x ^= cell.load(Ordering::Acquire);
        y = call(y ^ a) ^ x;
        z = z.rotate_left(1) ^ b ^ c ^ y;
    }
    x ^ y ^ z
}
