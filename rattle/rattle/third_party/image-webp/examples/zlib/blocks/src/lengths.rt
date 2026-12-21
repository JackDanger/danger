// deflate_compress.c - a compressor for DEFLATE
//
// Copyright 2016 Eric Biggers
//
// Permission is hereby granted, free of charge, to any person
// obtaining a copy of this software and associated documentation
// files (the "Software"), to deal in the Software without
// restriction, including without limitation the rights to use,
// copy, modify, merge, publish, distribute, sublicense, and/or sell
// copies of the Software, and to permit persons to whom the
// Software is furnished to do so, subject to the following
// conditions:
//
// The above copyright notice and this permission notice shall be
// included in all copies or substantial portions of the Software.
//
// THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND,
// EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES
// OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND
// NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT
// HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY,
// WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING
// FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR
// OTHER DEALINGS IN THE SOFTWARE.
//
// trees.c -- output deflated data using Huffman coding
// Copyright (C) 1995-2026 Jean-loup Gailly
// detect_data_type() function provided freely by Cosmin Truta, 2006
// For conditions of distribution and use, see copyright notice in zlib.h
// Modified by Anthropic, 2026-12-14

//! A guess at good code lengths. `codes::assign` checks it.

// A symbol's key is its count, and the symbol in the low nine bits. A join's has all of these set.
const SYMBOL: u32 = 511;

// The key of a node that is not there.
const NONE: u32 = 1 << 30;

// A greater count is taken for this one, so that no symbol's key passes `NONE`.
const MANY: u32 = 1 << 20;

/// The keys of the symbols that occur, two at least. Returns how many there are.
fn found(counts: &[u32], keys: &mut [u32; 292]) -> usize
    requires { length counts.now ≤ types.tokens-NEAR }
    ensures { (2 ≤ result) × (result ≤ types.tokens-NEAR) }
{
    let (mut symbol, mut n) = (0, 0);
    'symbols: while symbol < counts.len() {
        let count = if counts[symbol] < MANY {
            counts[symbol]
        } else {
            MANY
        };
        keys[n] = count << 9 | symbol as u32;
        n += (count > 0) as usize;
        symbol += 1;
    }
    if n == 0 {
        keys[0] = 0;
    }
    if n < 2 {
        keys[1] = (keys[0] & SYMBOL == 0) as u32;
        return 2;
    }
    n
}

/// It rises with the key: the count's exponent and first four digits as a float.
#[inline(always)]
fn bucket(key: u32) -> usize
    ensures { result < 512 }
{
    (((key >> 9) as i32 as f32).to_bits() >> 19).wrapping_add(16) as usize % 512
}

/// Puts the keys nearly in order.
fn spread(keys: &[u32; 292], n: usize, order: &mut [u32; 292])
    requires { n ≤ types.tokens-NEAR }
{
    let mut places = [0u16; 512];
    let (mut i, mut top) = (0, 0);
    'sizes: while i < n {
        let b = bucket(keys[i]);
        top = if b > top { b } else { top };
        places[b] = places[b].wrapping_add(1);
        i += 1;
    }
    let (mut b, mut start) = (0, 0u16);
    'starts: while b <= top {
        let next = start.wrapping_add(places[b]);
        places[b] = start;
        start = next;
        b += 1;
    }
    i = 0;
    'places: while i < n {
        let b = bucket(keys[i]);
        order[(places[b] as usize).min(291)] = keys[i];
        places[b] = places[b].wrapping_add(1);
        i += 1;
    }
}

fn sort(order: &mut [u32; 292], n: usize)
    requires { n ≤ types.tokens-NEAR }
{
    let mut i = 1;
    'insertions: while i < n {
        let (key, mut at) = (order[i], i);
        'back: while at > 0 && order[at - 1] > key {
            order[at] = order[at - 1];
            at -= 1;
        }
        order[at] = key;
        i += 1;
    }
}

#[inline(always)]
fn least(a: u32, b: u32) -> u32 {
    if a < b { a } else { b }
}

/// Joins the two lightest nodes, again and again. Sets how many joins were joined before each.
fn join(order: &[u32; 292], n: usize, joins: &mut [u32; 292], firsts: &mut [u16; 292])
    requires { n ≤ types.tokens-NEAR }
{
    let (mut made, mut leaf, mut inner) = (0, 0, 0);
    joins[0] = NONE;
    joins[1] = NONE;
    'joins: while made + 1 < n && leaf < 290 && inner < 290 {
        let (a, b) = (order[leaf], order[leaf + 1]);
        let (x, y) = (joins[inner], joins[inner + 1]);
        firsts[made] = inner as u16;
        let leaves = 1 + (b <= x) as usize - (y < a) as usize;
        let (a, b) = (a | SYMBOL, b | SYMBOL);
        let sum = least(
            least(a.wrapping_add(b), x.wrapping_add(y)),
            a.wrapping_add(x),
        );
        joins[made] = sum.wrapping_sub(SYMBOL);
        joins[made + 2] = NONE;
        made += 1;
        leaf += leaves;
        inner += 2 - leaves;
    }
}

/// How many codes have each length, cut to `most`. Returns how much of the space they take.
fn ranked(n: usize, firsts: &[u16; 292], most: usize, ranks: &mut [u32; 16]) -> u32
    requires { (2 ≤ n) × (n ≤ types.tokens-NEAR) × (most ≤ 15) }
{
    // The joins at a depth lie from `low` to `high`, and those below them before `low`.
    let (mut low, mut high) = (n as u32 - 2, n as u32 - 1);
    let (mut depth, mut total) = (1, 0u32);
    'depths: while depth < n && high > 0 && low < 292 {
        let next = firsts[low as usize] as u32;
        let leaves = high
            .wrapping_sub(low)
            .wrapping_mul(2)
            .wrapping_sub(low.wrapping_sub(next));
        let len = depth.min(most);
        ranks[len] = ranks[len].wrapping_add(leaves);
        total = total.wrapping_add(leaves << (most - len));
        (high, low) = (low, next);
        depth += 1;
    }
    total
}

/// Codes that were cut take too much of the space. One of the longest goes under a shorter one, so many times.
fn fit(ranks: &mut [u32; 16], most: usize, mut times: u32)
    requires { (1 ≤ most) × (most ≤ 15) }
{
    'times: while times > 0 {
        let mut len = most - 1;
        'shorter: while len > 0 && ranks[len] == 0 {
            len -= 1;
        }
        ranks[most] = ranks[most].wrapping_sub(1);
        ranks[len] = ranks[len].wrapping_sub(1);
        ranks[len + 1] = ranks[len + 1].wrapping_add(2);
        times -= 1;
    }
}

/// Sets the length of each symbol's code, at most `most`.
pub(crate) fn code_lengths(counts: &[u32], most: usize, lengths: &mut [u8])
    requires sized { length counts.now ≤ types.tokens-NEAR }
    requires most { (1 ≤ most) × (most ≤ 15) }
{
    let (mut keys, mut order, mut firsts) = ([0u32; 292], [NONE; 292], [0u16; 292]);
    let n = found(counts, &mut keys);
    spread(&keys, n, &mut order);
    sort(&mut order, n);
    join(&order, n, &mut keys, &mut firsts);
    let mut ranks = [0u32; 16];
    let total = ranked(n, &firsts, most, &mut ranks);
    fit(&mut ranks, most, total.saturating_sub(1 << most));

    let mut i = 0;
    'zeros: while i < lengths.len() {
        lengths[i] = 0;
        i += 1;
    }
    let (mut len, mut at) = (most, 0);
    'lengths: while len > 0 {
        let end = n.min(at + ranks[len] as usize % 512);
        'symbols: while at < end {
            let symbol = (order[at] & SYMBOL) as usize;
            if symbol < lengths.len() {
                lengths[symbol] = len as u8;
            }
            at += 1;
        }
        len -= 1;
    }
}
