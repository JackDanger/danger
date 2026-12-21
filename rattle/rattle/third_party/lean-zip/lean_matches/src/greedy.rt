// Modified by Anthropic, 2026-12-13

//! The searches that take each match as it comes.

use crate::chains::{LONGEST, REACH, SLOTS, hash, lead, link, longest, word};
use bytes::{extend_match, load32, match8};
use lean_blocks::Tokens;

/// How many bytes match those `back` before them, up to 8.
#[inline(always)]
fn short_match(data: &[u8], at: usize, back: usize) -> usize
    requires { (back ≤ at) × (at ≤ length data.now) }
    ensures within { (result ≤ 8) × (at + result ≤ length data.now) }
    ensures repeats { take result (drop at data.now) ≡ take result (drop (at - back) data.now) }
{
    let most = data.len() - at;
    if most < 8 {
        extend_match(data, at, at - back, 0, most)
    } else {
        match8(data, at, at - back)
    }
}

/// It tries only the last place with the same hash where a token started.
pub fn direct<'a>(data: &'a [u8]) -> Tokens<'a>
    ensures { specs.Reaches result data.now (length data.now) }
{
    let (mut tokens, mut heads, mut at) = (Tokens::new(data), vec![0; SLOTS], 0);
    let heads = heads.as_mut_slice();
    'places: while data.len() - at > 2 {
        let back = lead(heads, hash(word(data, at)), at) as usize;
        let reach = at.min(REACH);
        let mut len = short_match(data, at, back.min(reach));
        if (len > 2) & (0 < back) & (back <= reach) {
            if len == 8 {
                len = extend_match(data, at, at - back, len, (data.len() - at).min(LONGEST));
            }
            tokens.repeat(back, len);
            at += len;
            continue;
        }
        tokens.literal(data[at]);
        at += 1;
    }
    tokens.literals(at, data.len());
    tokens
}

/// It follows `depth` links, and links `cap` places inside a match.
#[inline(always)]
pub fn greedy<'a>(data: &'a [u8], depth: usize, cap: usize) -> Tokens<'a>
    ensures { specs.Reaches result data.now (length data.now) }
{
    let (mut tokens, mut heads, mut links, mut at) = (
        Tokens::new(data),
        vec![0; SLOTS],
        vec![0; SLOTS],
        0,
    );
    let (heads, links) = (heads.as_mut_slice(), links.as_mut_slice());
    'places: while data.len() - at > 2 {
        link(heads, links, hash(word(data, at)), at);
        let (len, back) = longest(data, links, at, depth, LONGEST, 2);
        if len <= 2 {
            tokens.literal(data[at]);
            at += 1;
            continue;
        }
        tokens.repeat(back, len);
        let (mut inside, last) = (at + 1, (at + cap.min(len - 1)).min(data.len() - 4));
        'inside: while inside <= last {
            link(heads, links, hash(load32(data, inside)), inside);
            inside += 1;
        }
        at += len;
    }
    tokens.literals(at, data.len());
    tokens
}
