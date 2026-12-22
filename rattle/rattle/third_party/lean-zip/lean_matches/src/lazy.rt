// Modified by Anthropic, 2026-12-13

//! The search that puts a match off if a better one starts at the next byte.

use crate::chains::{LONGEST, SLOTS, hash, link, longest, word};
use bytes::extend_match;
use lean_blocks::Tokens;

/// Every place is linked, so that is done ahead of the search for so many places at a time.
const STRETCH: usize = 16384;

/// The greatest distance of a match that is found by its three bytes.
const NEAR: usize = 4096;

#[derive(Clone, Copy)]
pub struct Effort {
    /// How many links to follow, at a match's place and at the next.
    pub depth: usize,
    pub lazy_depth: usize,
    /// A match of this length is not put off.
    pub good: usize,
    /// One of this length ends a walk.
    pub nice: usize,
    pub has_threes: bool,
    /// How often a match may be put off.
    pub steps: usize,
}

#[inline(always)]
fn is_better(len: usize, back: usize, next_len: usize, next_back: usize) -> bool
    ensures { result ≡ true → len < next_len }
{
    let (near, next_near) = (
        back.leading_zeros() as u64,
        next_back.leading_zeros() as u64,
    );
    len < next_len
        && ((next_len - len) as u64)
            .wrapping_mul(4)
            .wrapping_add(next_near)
            > near + 2
}

#[inline(never)]
fn link_fours(data: &[u8], mut at: usize, to: usize, heads: &mut [u32], links: &mut [u16])
    requires inside { to + 2 ≤ length data.now }
    requires sized { (types.chains-SLOTS ≤ length heads.old) × (types.chains-SLOTS ≤ length links.old) }
{
    'places: while at < to {
        link(heads, links, hash(word(data, at)), at);
        at += 1;
    }
}

#[inline(never)]
fn link_threes(data: &[u8], mut at: usize, to: usize, heads: &mut [u32], links: &mut [u16])
    requires inside { to + 2 ≤ length data.now }
    requires sized { (types.chains-SLOTS ≤ length heads.old) × (types.chains-SLOTS ≤ length links.old) }
{
    'places: while at < to {
        link(
            heads,
            links,
            ((word(data, at) & 0xff_ffff).wrapping_mul(2654435761) / 131072) as usize,
            at,
        );
        at += 1;
    }
}

/// Finds tokens from `at` to `stop` or beyond, and returns where they end.
#[inline(never)]
fn stretch(
    data: &[u8],
    mut at: usize,
    stop: usize,
    effort: &Effort,
    fours: &[u16],
    threes: &[u16],
    tokens: &mut Tokens,
) -> usize
    requires start { specs.Reaches tokens.old data.now at × (at < stop) × (stop + 2 ≤ length data.now) }
    requires sized { (types.chains-SLOTS ≤ length fours.now) × (types.chains-SLOTS ≤ length threes.now) }
    ensures { specs.Reaches tokens.new data.now result × (stop ≤ result) × (result ≤ length data.now) }
{
    let end = data.len();
    'places: while at < stop {
        let three = at.wrapping_sub(threes[at % SLOTS] as usize) % SLOTS;
        let has_three = effort.has_threes
            && 0 < three
            && three <= at.min(NEAR)
            && extend_match(data, at, at - three, 0, 3) == 3;
        let least = if has_three { 3 } else { 2 };
        let (mut len, mut back) = longest(data, fours, at, effort.depth, effort.nice, least);
        if len <= least {
            if !has_three {
                tokens.literal(data[at]);
                at += 1;
                continue;
            }
            (len, back) = (3, three);
        }
        let (mut steps, mut depth) = (effort.steps, effort.lazy_depth);
        'later: while steps > 0 && len < effort.good && end - at > 3 {
            let least = len.min(effort.nice.wrapping_sub(1)).max(2);
            let (next_len, next_back) = longest(data, fours, at + 1, depth, effort.nice, least);
            if !is_better(len, back, next_len, next_back) {
                break;
            }
            tokens.literal(data[at]);
            (at, len, back, steps, depth) = (
                at + 1,
                next_len,
                next_back,
                steps - 1,
                effort.depth / 4,
            );
        }
        tokens.repeat(back, len);
        at += len;
    }
    at
}

pub fn lazy<'a>(data: &'a [u8], effort: &Effort) -> Tokens<'a>
    ensures { specs.Reaches result data.now (length data.now) }
{
    let (mut heads, mut fours) = (vec![0; SLOTS], vec![0; SLOTS]);
    let (mut three_heads, mut threes) = (vec![0; SLOTS], vec![0; SLOTS]);
    let (mut tokens, mut at, mut linked) = (Tokens::new(data), 0, 0);
    'stretches: while data.len() - at > 2 {
        let stop = at + (data.len() - 2 - at).min(STRETCH);
        let ahead = stop + (data.len() - 2 - stop).min(LONGEST);
        link_fours(data, linked, ahead, &mut heads, &mut fours);
        if effort.has_threes {
            link_threes(data, linked, ahead, &mut three_heads, &mut threes);
        }
        linked = ahead;
        at = stretch(data, at, stop, effort, &fours, &threes, &mut tokens);
    }
    tokens.literals(at, data.len());
    tokens
}
