// Modified by Anthropic, 2026-12-13

//! Where blocks end, and their codes. The writer checks what is chosen here.

use common::{distance_extra, fixed_distances, fixed_lengths, length_extra, length_symbol};
use crate::header::{BOTH, Header};
use crate::lengths::code_lengths;
use crate::tokens::{END, HIGH, Seen};

/// A block that ends at a change stands for so many bytes at least, and ends anyway after so many.
const LEAST: usize = 10000;
const MOST: usize = 300000;

/// A dynamic block: the token where it ends, and the lengths of both codes.
#[derive(Clone, Copy)]
pub(crate) struct Part {
    pub(crate) end: usize,
    pub(crate) lengths: [u8; BOTH],
}

/// One block with the fixed codes, or the parts. Without any, the input is stored.
#[derive(Drop)]
pub(crate) struct Plan {
    pub(crate) is_fixed: bool,
    pub(crate) parts: Vec<Part>,
    pub(crate) bytes: u64,
    bits: u64,
}

/// How often each symbol of both codes occurs, and the bits that don't depend on codes.
fn symbols(seen: &Seen) -> ([u32; BOTH], u64) {
    let (mut counts, mut bits) = ([0u32; BOTH], 3u64);
    counts[..END].copy_from_slice(&seen[..END]);
    counts[END] = 1;
    let (mut len, mut far) = (3, 0);
    'lengths: while len <= 258 {
        let (symbol, times) = (length_symbol(len), seen[len + 253]);
        counts[257 + symbol] = counts[257 + symbol].wrapping_add(times);
        bits = bits.wrapping_add((times as u64).wrapping_mul(length_extra(symbol) as u64));
        len += 1;
    }
    'distances: while far < 30 {
        counts[286 + far] = seen[HIGH + 1 + far];
        bits = bits.wrapping_add(
            (counts[286 + far] as u64).wrapping_mul(distance_extra(far) as u64),
        );
        far += 1;
    }
    (counts, bits)
}

fn weighed(counts: &[u32], lengths: &[u8]) -> u64 {
    let (mut i, mut bits) = (0, 0u64);
    'symbols: while i < counts.len().min(lengths.len()) {
        bits = bits.wrapping_add((counts[i] as u64).wrapping_mul(lengths[i] as u64));
        i += 1;
    }
    bits
}

/// Counts the tokens from `i` on, until `at` has grown to `stop` by the bytes that they stand for.
#[inline(never)]
fn count(
    tokens: &[u32],
    mut i: usize,
    mut at: usize,
    stop: usize,
    seen: &mut Seen,
) -> (usize, usize) {
    'tokens: while i < tokens.len() && at < stop {
        let low = (tokens[i] % 512) as usize;
        // A literal adds to an unused count, and the next to another, so that it needn't wait.
        let (high, len) = if low < END {
            (i % 64 + 32, 1)
        } else {
            ((tokens[i] >> 24) as usize, low - 253)
        };
        seen[low] = seen[low].wrapping_add(1);
        seen[HIGH + high] = seen[HIGH + high].wrapping_add(1);
        at = at.wrapping_add(len);
        i += 1;
    }
    (i, at)
}

/// How many tokens are of each kind: literals by their top two bits and their lowest, short matches, long ones.
fn kinds(seen: &Seen) -> [u64; 10] {
    let (mut all, mut part) = ([0u64; 10], 0);
    'parts: while part < 4 {
        let (mut low, mut even, mut odd) = (64 * part, 0u32, 0u32);
        'pairs: while low < 64 * part + 64 {
            (even, odd) = (
                even.wrapping_add(seen[low]),
                odd.wrapping_add(seen[low + 1]),
            );
            low += 2;
        }
        (all[2 * part], all[2 * part + 1]) = (even as u64, odd as u64);
        part += 1;
    }
    all[8] = sum(&seen[END..END + 6]);
    all[9] = sum(&seen[HIGH + 1..HIGH + 31]).wrapping_sub(all[8]);
    all
}

fn sum(counts: &[u32]) -> u64 {
    let (mut i, mut all) = (0, 0u32);
    'counts: while i < counts.len() {
        all = all.wrapping_add(counts[i]);
        i += 1;
    }
    all as u64
}

/// Whether the `new` tokens of a block of `bytes` bytes differ enough from the `old` ones before them.
fn is_change(before: &[u64; 10], now: &[u64; 10], old: u64, new: u64, bytes: u64) -> bool {
    let (mut kind, mut change) = (0, (bytes / 4096).wrapping_mul(old));
    'kinds: while kind < 10 {
        let added = now[kind].wrapping_sub(before[kind]);
        change = change.wrapping_add(
            added
                .wrapping_mul(old)
                .abs_diff(before[kind].wrapping_mul(new)),
        );
        kind += 1;
    }
    old > 0 && change >= (new.wrapping_mul(200) / 512).wrapping_mul(old)
}

impl Plan {
    fn new() -> Plan {
        Plan {
            is_fixed: false,
            parts: Vec::new(),
            bytes: 0,
            bits: 7,
        }
    }

    fn add(&mut self, end: usize, seen: &Seen) {
        let ((counts, bits), mut lengths) = (symbols(seen), [0u8; BOTH]);
        code_lengths(&counts[..286], false, &mut lengths[..286]);
        code_lengths(&counts[286..], false, &mut lengths[286..]);
        let header = Header::new(&lengths).map_or(0, |header| header.cost);
        self.bits = self
            .bits
            .wrapping_add(bits)
            .wrapping_add(header as u64)
            .wrapping_add(weighed(&counts, &lengths));
        self.bytes = self.bits / 8;
        self.parts.push(Part { end, lengths });
    }

    /// The shortest of a block with its own codes, one with the fixed codes, and `len` stored bytes.
    pub(crate) fn whole(seen: &Seen, len: usize) -> Plan {
        let (mut plan, (counts, bits)) = (Plan::new(), symbols(seen));
        plan.add(usize::MAX, seen);
        let (near, far) = (
            weighed(&counts[..286], fixed_lengths()),
            weighed(&counts[286..], fixed_distances()),
        );
        let fixed = bits.wrapping_add(near).wrapping_add(far).wrapping_add(7) / 8;
        if fixed < plan.bytes {
            (plan.is_fixed, plan.bytes) = (true, fixed);
        }
        let stored = len.saturating_add(len.saturating_sub(1) / 65535 * 5 + 5) as u64;
        if stored < plan.bytes {
            return Plan {
                bytes: stored,
                ..Plan::new()
            };
        }
        plan
    }

    /// Blocks of so many tokens.
    pub(crate) fn even(tokens: &[u32], size: usize) -> Plan
        requires { 0 < size }
    {
        let (mut plan, mut i) = (Plan::new(), 0);
        'blocks: loop {
            let (end, mut seen) = (i + size.min(tokens.len() - i), [0; HIGH + 256]);
            count(&tokens[..end], i, 0, usize::MAX, &mut seen);
            plan.add(end, &seen);
            if end == tokens.len() {
                return plan;
            }
            i = end;
        }
    }

    /// Blocks that end where the tokens change in kind, which is checked `apart` tokens apart.
    pub(crate) fn at_changes(tokens: &[u32], len: usize, apart: usize) -> Plan {
        let (mut plan, mut seen, mut before) = (Plan::new(), [0; HIGH + 256], [0; 10]);
        let last = len.saturating_sub(LEAST - 1);
        let (mut first, mut start, mut i, mut at) = (0usize, 0usize, 0usize, 0);
        'checks: loop {
            let checked = i;
            (i, at) = count(
                tokens,
                i,
                at,
                last.min(start.saturating_add(LEAST)),
                &mut seen,
            );
            let some = &tokens[..tokens.len().min(checked.saturating_add(apart))];
            (i, at) = count(some, i, at, last.min(start.saturating_add(MOST)), &mut seen);
            if at >= last || i <= checked || i >= tokens.len() {
                break;
            }
            let (now, bytes) = (kinds(&seen), at.wrapping_sub(start));
            let (old, new) = (checked.wrapping_sub(first) as u64, (i - checked) as u64);
            if bytes >= MOST || is_change(&before, &now, old, new, bytes as u64) {
                plan.add(i, &seen);
                (first, start, seen, before) = (i, at, [0; HIGH + 256], [0; 10]);
            } else {
                before = now;
            }
        }
        count(tokens, i, 0, usize::MAX, &mut seen);
        plan.add(usize::MAX, &seen);
        plan
    }
}
