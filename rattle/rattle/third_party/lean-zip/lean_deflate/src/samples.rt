// Modified by Anthropic, 2026-12-13

//! What samples of the input suggest. A large input has four, evenly spread.

use crate::LARGE;
use bytes::load32;

const SAMPLE: usize = 32768;

/// How many words of four bytes start in a sample.
const WORDS: usize = SAMPLE - 3;

fn sample(data: &[u8], which: usize) -> &[u8]
    requires { types.samples-SAMPLE ≤ length data.now }
    ensures { length result.now ≡ types.samples-SAMPLE }
{
    let last = data.len() - SAMPLE;
    data.split_at((which.wrapping_mul(last) / 3).min(last))
        .1
        .split_at(SAMPLE)
        .0
}

/// How many words have the hash of an earlier one.
fn collisions(sample: &[u8]) -> usize
    requires { length sample.now ≡ types.samples-SAMPLE }
    ensures { result ≤ types.samples-SAMPLE }
{
    let mut seen = vec![0u32; 32768];
    let (mut at, mut count) = (0, 0);
    'words: while at < WORDS {
        let hash = load32(sample, at).wrapping_mul(2654435761) / 4096;
        let (word, bit) = ((hash / 32) as usize, 1 << hash % 32);
        count += (seen[word] & bit != 0) as usize;
        seen[word] |= bit;
        at += 1;
    }
    count
}

/// The logarithm to base 2, times 2^30.
fn log(n: u16) -> u64 {
    let zeros = (n | 1).leading_zeros() % 16;
    let (mut fraction, mut bits, mut left) = (
        (n as u64) << (zeros + 16),
        (15 - zeros) as u64,
        30u32,
    );
    'bits: while left > 0 {
        let square = fraction.wrapping_mul(fraction);
        let carry = square >> 63;
        (fraction, bits, left) = (square >> (31 + carry % 2), bits << 1 | carry, left - 1);
    }
    bits
}

/// Whether a byte holds 7.6 bits or more, which is 15 less the mean logarithm of its count.
fn has_high_entropy(sample: &[u8]) -> bool {
    let mut counts = [0u16; 256];
    let mut at = 0;
    'bytes: while at < sample.len() {
        counts[sample[at] as usize] = counts[sample[at] as usize].wrapping_add(1);
        at += 1;
    }
    let (mut byte, mut sum) = (0, 0u64);
    'counts: while byte < 256 {
        sum = sum.wrapping_add(log(counts[byte]).wrapping_mul(counts[byte] as u64));
        byte += 1;
    }
    sum <= (37 << 45) / 5
}

pub(crate) fn seems_random(data: &[u8]) -> bool {
    let mut which = 0;
    'samples: while which < 4 && data.len() >= LARGE {
        let sample = sample(data, which);
        if !has_high_entropy(sample) || collisions(sample) * 32 >= WORDS {
            break;
        }
        which += 1;
    }
    which == 4
}

/// Whether to look for matches of three bytes.
pub(crate) fn wants_threes(data: &[u8]) -> bool {
    let mut which = 0;
    'samples: while which < 4
        && data.len() >= LARGE
        && collisions(sample(data, which)) * 100 >= WORDS * 61
    {
        which += 1;
    }
    which < 4
}

/// How many of every 64th of the first bytes repeat the one before.
pub(crate) fn repeats(data: &[u8]) -> usize {
    let (mut at, mut count) = (64, 0usize);
    'bytes: while at < data.len().min(4096) {
        count = count.wrapping_add((data[at] == data[at - 1]) as usize);
        at += 64;
    }
    count
}

/// A HyperLogLog estimate of how many in a thousand aligned words differ.
fn distinct_in(sample: &[u8]) -> usize
    requires { length sample.now ≡ types.samples-SAMPLE }
    ensures { result ≤ 1000 }
{
    let mut ranks = [0u32; 64];
    let mut at = 0;
    'words: while at < WORDS {
        let x = load32(sample, at);
        let x = (x ^ x >> 16).wrapping_mul(0x7feb_352d);
        let x = (x ^ x >> 15).wrapping_mul(0x846c_a68b);
        let x = x ^ x >> 16;
        let rank = &mut ranks[(x % 64) as usize];
        *rank = (*rank).max((x >> 6).trailing_zeros().min(14) + 1);
        at += 4;
    }
    let (mut i, mut score) = (0, 0usize);
    'ranks: while i < 64 {
        score = score.wrapping_add(32768 >> ranks[i] % 16);
        i += 1;
    }
    (11_616_000 / score.max(1)).min(1000)
}

/// The least, mean and greatest of the samples' estimates.
pub(crate) fn distinct(data: &[u8]) -> (usize, usize, usize)
    requires { types.samples-SAMPLE ≤ length data.now }
{
    let (a, b) = (distinct_in(sample(data, 0)), distinct_in(sample(data, 1)));
    let (c, d) = (distinct_in(sample(data, 2)), distinct_in(sample(data, 3)));
    (
        a.min(b).min(c.min(d)),
        (a + b + c + d) / 4,
        a.max(b).max(c.max(d)),
    )
}
