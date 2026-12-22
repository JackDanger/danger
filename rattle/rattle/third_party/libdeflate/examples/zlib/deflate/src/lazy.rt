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
// Modified by Anthropic, 2026-12-14

//! The search that takes a match unless a better one starts just after it.

use crate::links::Links;
use crate::prices::Counts;
use crate::{LONGEST, REACH, STRETCH, TAIL};
use blocks::Blocks;
use bytes::{extend_match, load64, match8};

/// The distance from `from` back to `place`, made to fit a match at `at`.
#[inline(always)]
fn distance(from: usize, place: usize, at: usize) -> usize
    requires { 1 ≤ at }
    ensures { (1 ≤ result) × (result ≤ at) × (result ≤ types.REACH) }
{
    ((from.wrapping_sub(place).wrapping_sub(1) & (REACH - 1)) + 1).min(at)
}

/// The better of the matches at the two links of a place, up to 8 bytes of it: its length and distance.
#[inline(always)]
fn probe(data: &[u8], at: usize, long: &Links, short: &Links) -> (usize, usize)
    requires { (1 ≤ at) × (at + 8 ≤ length data.now) }
    ensures within { (result.0 ≤ 8) × (1 ≤ result.1) × (result.1 ≤ at) × (result.1 ≤ types.REACH) }
    ensures repeats { specs.Repeats data.now at result.1 result.0 }
{
    let (near, far) = (
        distance(at, short.before(at), at),
        distance(at, long.before(at), at),
    );
    let (near_len, far_len) = (match8(data, at, at - near), match8(data, at, at - far));
    if far_len > near_len {
        (far_len, far)
    } else {
        (near_len, near)
    }
}

/// Whether the second match is worth `skipped` literals before it.
#[inline(always)]
fn is_better(len: usize, back: usize, next_len: usize, next_back: usize, skipped: usize) -> bool
    requires first { (len ≤ types.LONGEST) × (back ≤ types.REACH) }
    requires next { (next_len ≤ types.LONGEST) × (next_back ≤ types.REACH) × (skipped ≤ 2) }
    ensures { result ≡ true → len ≤ next_len }
{
    let (near, next_near) = (
        (back as u32).leading_zeros() as usize,
        (next_back as u32).leading_zeros() as usize,
    );
    (next_len >= len) & (4 * next_len + next_near > 4 * len + near + 2 * skipped)
}

/// Finds tokens from `at` to `stop` or beyond, and returns where they end. A match has `least` bytes or more.
#[inline(never)]
fn stretch(
    data: &[u8],
    mut at: usize,
    stop: usize,
    least: usize,
    overlap: usize,
    depth: usize,
    long: &Links,
    short: &Links,
    blocks: &mut Blocks,
) -> usize
    requires ready { specs.Ready blocks.old data.now at stop }
    requires inside { (1 ≤ at) × (at ≤ stop) × (stop + types.TAIL ≤ length data.now) }
    requires lengths { (3 ≤ least) × (overlap ≤ 8) }
    ensures { specs.Passed blocks.old blocks.new stop result }
{
    let end = data.len();
    'places: while at < stop {
        let (mut len, mut back) = probe(data, at, long, short);
        if len < least {
            blocks.literal(data[at]);
            at += 1;
            continue;
        }
        'short: while len < 8 && at + 1 < stop {
            let (next_len, next_back) = probe(data, at + 1, long, short);
            if !is_better(len, back, next_len, next_back, 1) {
                break;
            }
            blocks.literal(data[at]);
            (at, len, back) = (at + 1, next_len, next_back);
        }
        if len == 8 {
            len = extend_match(data, at, at - back, len, (end - at).min(LONGEST));
            // A longer match holds the bytes around this one's end, so it is among their links.
            let mut from = at + len - overlap;
            let (mut place, mut nearest, mut left) = (from, 0, depth);
            'links: while left > 0 && len < LONGEST && at + 2 < stop {
                place = long.before(place);
                let next_back = distance(from, place, at);
                if next_back <= nearest {
                    break;
                }
                (nearest, left) = (next_back, left - 1);
                let differ = load64(data, at - next_back) ^ load64(data, at);
                if differ < 65536 {
                    let start = at + (differ > 0) as usize + (differ > 255) as usize;
                    let next_len = extend_match(
                        data,
                        start,
                        start - next_back,
                        0,
                        (end - start).min(LONGEST),
                    );
                    if is_better(len, back, next_len, next_back, start - at) {
                        blocks.literals(at, start);
                        (at, len, back) = (start, next_len, next_back);
                        from = at + len - overlap;
                        (place, nearest) = (from, 0);
                    }
                }
            }
        }
        blocks.repeat(back, len);
        at += len;
    }
    at
}

pub(crate) fn search(data: &[u8], depth: usize, blocks: &mut Blocks) -> usize
    requires { specs.Fresh blocks.old data.now }
    ensures { specs.Passed blocks.old blocks.new (length data.now - types.TAIL) result }
{
    if data.len() <= TAIL {
        return 0;
    }
    let size = data.len().min(2 * REACH);
    let (mut long, mut short, mut counts) = (Links::new(size), Links::new(size), Counts::new(data));
    blocks.literal(data[0]);
    let (mut at, mut linked, mut turn, mut is_dear) = (1, 0, 0usize, true);
    'stretches: while data.len() - at > TAIL {
        let stop = at + (data.len() - at - TAIL).min(STRETCH);
        blocks.reserve(at, stop - at);
        turn = turn.wrapping_add(1);
        if turn % 16 == 8 {
            counts.learn(blocks);
            if is_dear != counts.are_dear(is_dear) {
                (linked, is_dear) = (at - at.min(REACH), !is_dear);
            }
        }
        let (least, key) = if is_dear { (3, 5) } else { (4, 7) };
        let ahead = stop + (data.len() - 8 - stop).min(LONGEST);
        long.add(data, linked, ahead, key);
        short.add(data, linked, ahead, least);
        linked = ahead;
        let depth = long.depth(at, stop, depth);
        at = stretch(
            data,
            at,
            stop,
            least as usize,
            key as usize - 2,
            depth,
            &long,
            &short,
            blocks,
        );
    }
    at
}
