// Modified by Anthropic, 2026-12-13

//! Chains of the places whose first bytes have the same hash.

use bytes::{extend_match, load16, load32};

/// The greatest length and distance of a match.
pub(crate) const LONGEST: usize = 258;
pub(crate) const REACH: usize = 32768;

/// How long the tables of heads and of links are.
pub(crate) const SLOTS: usize = 65536;

/// The next four bytes, or the last three.
#[inline(always)]
pub(crate) fn word(data: &[u8], at: usize) -> u32
    requires { at + 3 ≤ length data.now }
{
    if data.len() - at > 3 {
        load32(data, at)
    } else {
        load16(data, at) as u32 | (data[at + 2] as u32) << 16
    }
}

#[inline(always)]
pub(crate) fn hash(word: u32) -> usize
    ensures { result < types.chains-SLOTS }
{
    (word.wrapping_mul(0x1e35_a7bd) / 65536) as usize
}

/// Makes `at` the head of a chain, and tells how far back the head was. That is out of reach for a new chain.
#[inline(always)]
pub(crate) fn lead(heads: &mut [u32], slot: usize, at: usize) -> u32
    requires { slot < length heads.old }
{
    let (place, head) = ((at.wrapping_add(SLOTS) & 0xffff_ffff) as u32, heads[slot]);
    heads[slot] = place;
    place.wrapping_sub(head)
}

/// A link is the low bits of the place before, or of one just out of reach.
#[inline(always)]
pub(crate) fn link(heads: &mut [u32], links: &mut [u16], slot: usize, at: usize)
    requires { (slot < length heads.old) × (types.chains-SLOTS ≤ length links.old) }
{
    let back = lead(heads, slot, at).min(REACH as u32 + 1) as usize;
    links[at % SLOTS] = (at.wrapping_sub(back) % SLOTS) as u16;
}

/// The first of the longest matches among `depth` links, if it has more than `len` bytes: its length and distance.
/// One of `nice` bytes ends the walk.
#[inline(always)]
pub(crate) fn longest(
    data: &[u8],
    links: &[u16],
    at: usize,
    mut depth: usize,
    nice: usize,
    mut len: usize,
) -> (usize, usize)
    requires { (at + 3 ≤ length data.now) × (types.chains-SLOTS ≤ length links.now) × (2 ≤ len) }
    ensures { len < result.0 → specs.Found data.now at result.1 result.0 }
{
    let (reach, most) = (at.min(REACH), (data.len() - at).min(LONGEST));
    let (mut place, mut back, mut best) = (links[at % SLOTS] as usize, 0, 0);
    'longer: while len < nice.min(most) {
        // A longer match has the two bytes around this one's end.
        let ends = data.split_at(len - 1).1;
        let last = load16(ends, at);
        'links: loop {
            let next = at.wrapping_sub(place) % SLOTS;
            if depth == 0 || next <= back || next > reach {
                return (len, best);
            }
            (place, back, depth) = (links[place] as usize, next, depth - 1);
            if load16(ends, at - back) == last {
                break;
            }
        }
        let found = extend_match(data, at, at - back, 0, most);
        if found > len {
            (len, best) = (found, back);
        }
    }
    (len, best)
}
