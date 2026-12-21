// Modified by Anthropic, 2026-12-13

//! lean-zip's optimal parse. It finds the matches of a region, then the cheapest way from each place to the
//! region's end, going backwards.
//!
//! A step is 0 for a literal. A match has its length in the low nine bits, its distance less 1 from bit 10 on,
//! and its distance symbol from bit 25 on. A cost is in the high half of a word, with its first step in the low
//! half, so of two equal costs the literal or the nearer match is less. Bit 9 puts a shortened match last.

#![total]

mod matches;
mod prices;

use bytes::extend_match;
use lean_blocks::{ALL, NEAR, Tokens, code_lengths, length_symbol};
use matches::{Chains, SLOTS};
use prices::Prices;
use std::vec::Zeroable;

const REGION: usize = 262144;
const LONGEST: usize = 258;

fn zeros<T: Zeroable + Copy>(len: usize) -> Vec<T>
    ensures { length result ≡ len }
{
    let mut all = Vec::new();
    all.extend_zeroed(len);
    all
}

/// How often the steps through a region use each symbol.
fn count(region: &[u8], steps: &[u32]) -> [u32; ALL]
    requires { length region.now ≤ length steps.now × length region.now ≤ types.REGION }
{
    let (mut counts, mut i) = ([0u32; ALL], 0);
    counts[256] = 1;
    'steps: while i < region.len() {
        let (len, far) = (
            ((steps[i] & 511) as usize).min(LONGEST),
            NEAR + (steps[i] >> 25 & 31) as usize,
        );
        let near = if len < 3 {
            region[i] as usize
        } else {
            257 + length_symbol(len)
        };
        counts[near] = counts[near].wrapping_add(1);
        counts[far] = counts[far].wrapping_add((len >= 3) as u32);
        i += len.max(1);
    }
    counts
}

/// Takes the steps, which start at `from`, up to `stop` or beyond. Returns where they end.
#[inline(never)]
fn follow(
    data: &[u8],
    from: usize,
    mut at: usize,
    stop: usize,
    steps: &[u32],
    tokens: &mut Tokens,
) -> usize
    requires ready { specs.Reaches tokens.old data.now at × (at ≤ length data.now) }
    requires inside { (from ≤ at) × (stop ≤ length data.now) × (stop ≤ from + length steps.now) }
    ensures { specs.Reaches tokens.new data.now result × (stop ≤ result) × (result ≤ length data.now) }
{
    'steps: while at < stop {
        let step = steps[at - from];
        let (len, distance) = ((step & 511) as usize, (step >> 10 & 0x7fff) as usize + 1);
        if len >= 3 && len <= (data.len() - at).min(LONGEST) && distance <= at {
            let found = extend_match(data, at, at - distance, 0, len);
            if found == len {
                tokens.repeat(distance, found);
                at += found;
                continue;
            }
        }
        tokens.literal(data[at]);
        at += 1;
    }
    at
}

/// The fast parse (level 9) searches less, shortens no match and knows only the prices of the fixed codes.
pub fn parse<'a>(data: &'a [u8], is_fast: bool) -> Tokens<'a>
    ensures { specs.Reaches result data.now (length data.now) }
{
    let (depth, skip) = if is_fast { (64, 128) } else { (256, 64) };
    let most = data.len().min(REGION);
    let (mut found, mut counts, mut costs, mut steps) = (
        zeros(SLOTS * most),
        zeros(most),
        zeros(most + 512),
        zeros(most),
    );
    let (found, counts, costs, steps) = (
        found.as_mut_slice(),
        counts.as_mut_slice(),
        costs.as_mut_slice(),
        steps.as_mut_slice(),
    );
    let (mut tokens, mut chains, fixed) = (Tokens::new(data), Chains::new(), Prices::fixed());
    let (mut from, mut at) = (0, 0);
    'regions: while from < data.len() {
        let len = (data.len() - from).min(REGION);
        let region = data.split_at(from).1.split_at(len).0;
        let used = chains.search(data, from, len, depth, skip, steps, found, counts);
        let matches = found.split_at(used).0;
        if is_fast {
            fixed.plan_whole(region, matches, counts, costs, steps);
        } else {
            fixed.plan_any(region, matches, counts, costs, steps);
            Prices::new(&code_lengths(&count(region, steps))).plan_any(
                region, matches, counts, costs, steps,
            );
        }
        at = follow(data, from, at, from + len, steps, &mut tokens);
        from += len;
    }
    tokens
}
