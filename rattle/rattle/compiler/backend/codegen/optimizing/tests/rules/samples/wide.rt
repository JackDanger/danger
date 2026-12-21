// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use core::simd::Simd;

pub fn grow(from: &[u8], to: &mut [u32]) {
    for (to, &from) in to.iter_mut().zip(from) {
        *to = from as u32;
    }
}

pub fn takes_from_twin(words: &mut [u32], key: u32) {
    for word in words {
        *word ^= key;
    }
}

pub fn twin_for(from: &[f64], to: &mut [[f64; 6]]) {
    for (&from, to) in from.iter().zip(to) {
        *to = [from; 6];
    }
}

pub fn is_spread(from: &[f64], to: &mut [[f64; 4]]) {
    for (&from, to) in from.iter().zip(to) {
        *to = [from; 4];
    }
}

pub unsafe fn moves(from: *const u32, to: *mut u32, count: usize) {
    for at in 0..count {
        unsafe { *to.add(at) = *from.add(at) };
    }
}

pub fn tail(from: &[u8], to: &mut [u8], key: u8) {
    for (to, &from) in to.iter_mut().zip(from) {
        *to = from ^ key;
    }
}

pub unsafe fn moves_once(to: *mut u8, count: usize, byte: u8) {
    for at in 0..count {
        unsafe { *to.add(at) = byte };
    }
}

pub fn lead(words: &[u64], width: usize, count: usize) -> u64 {
    let mut sum = 0;
    for at in 0..count {
        sum ^= words[at * width];
    }
    sum
}

pub fn is_short(a: &[u8], b: &[u8], mut at: usize, mut count: u32) -> u64 {
    let mut bits = 0u64;
    while count <= 56 {
        bits |= ((a[at] ^ b[at]) as u64) << count;
        at += 1;
        count += 8;
    }
    bits
}

pub fn feeds_zip(from: &[u8; 32]) -> [u16; 32] {
    Simd::from_array(*from).cast::<u16>().to_array()
}

pub fn only_spreads(pairs: &[(f64, f64)], by: &[f64]) -> (f64, f64) {
    let (mut x, mut y) = (0.0, 0.0);
    for (pair, by) in pairs.iter().zip(by) {
        x += pair.0 * *by;
        y += pair.1 * *by;
    }
    (x, y)
}

pub fn order_of_words(words: &[i64]) -> i64 {
    let mut most = i64::MIN;
    for &word in words {
        most = most.max(word);
    }
    most
}

pub fn has_product(words: &[u32]) -> u32 {
    let mut product = 1u32;
    for &word in words {
        product = product.wrapping_mul(word);
    }
    product
}

pub fn clear_rows(rows: &mut [[u64; 8]]) {
    for row in rows {
        *row = [0; 8];
    }
}
