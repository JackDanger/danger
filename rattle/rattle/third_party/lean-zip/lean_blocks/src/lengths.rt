// Modified by Anthropic, 2026-12-13

//! lean-zip's code lengths. `codes::assign` checks them.

// A symbol's key is its count, and 511 less the symbol in the low nine bits. A join's has none of these set.
const SYMBOL: u64 = 511;

// The key of a node that is not there.
const NONE: u64 = 1 << 60;

/// The keys of the symbols that occur. Returns how many there are.
fn found(counts: &[u32], keys: &mut [u64; 292]) -> usize
    requires { length counts.now ≤ types.tokens-NEAR }
    ensures { result ≤ length counts.now }
{
    let (mut symbol, mut n) = (counts.len(), 0);
    'symbols: while symbol > 0 {
        symbol -= 1;
        keys[n] = (counts[symbol] as u64) << 9 | SYMBOL - symbol as u64;
        n += (counts[symbol] > 0) as usize;
    }
    n
}

/// It rises with the key: the count's exponent and first four digits as a float.
#[inline(always)]
fn bucket(key: u64) -> usize
    ensures { result < 512 }
{
    (((key >> 9).min(0x40_0000) as i32 as f32).to_bits() >> 19).wrapping_add(16) as usize % 512
}

/// Puts the keys nearly in order.
fn spread(keys: &[u64; 292], n: usize, order: &mut [u64; 292])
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

fn sort(order: &mut [u64; 292], n: usize)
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
fn least(a: u64, b: u64) -> u64 {
    if a < b { a } else { b }
}

/// Joins the two lightest nodes, again and again. Among equals, the oldest join goes first.
/// Sets how many joins were joined before each.
fn join(order: &[u64; 292], n: usize, joins: &mut [u64; 292], firsts: &mut [u16; 292])
    requires { n ≤ types.tokens-NEAR }
{
    let (mut made, mut leaf, mut inner) = (0, 0, 0);
    joins[0] = NONE;
    joins[1] = NONE;
    'joins: while made + 1 < n && leaf < 290 && inner < 290 {
        let (a, b) = (order[leaf], order[leaf + 1]);
        let (x, y) = (joins[inner], joins[inner + 1]);
        firsts[made] = inner as u16;
        let leaves = 1 + (b < x) as usize - (y <= a) as usize;
        let (a, b) = (a & !SYMBOL, b & !SYMBOL);
        joins[made] = least(
            least(a.wrapping_add(b), x.wrapping_add(y)),
            a.wrapping_add(x),
        );
        joins[made + 2] = NONE;
        made += 1;
        leaf += leaves;
        inner += 2 - leaves;
    }
}

/// How many codes have each length, cut to 15.
fn ranked(n: usize, firsts: &[u16; 292], ranks: &mut [u32; 16])
    requires { (2 ≤ n) × (n ≤ types.tokens-NEAR) }
{
    // The joins at a depth lie from `low` to `high`, and those below them before `low`.
    let (mut low, mut high, mut depth) = (n as u32 - 2, n as u32 - 1, 1);
    'depths: while depth < n && high > 0 && low < 292 {
        let next = firsts[low as usize] as u32;
        let leaves = high
            .wrapping_sub(low)
            .wrapping_mul(2)
            .wrapping_sub(low.wrapping_sub(next));
        let len = depth.min(15);
        ranks[len] = ranks[len].wrapping_add(leaves);
        (high, low) = (low, next);
        depth += 1;
    }
}

/// The same for a header's code, cut to 7. Here the newest join goes first.
fn ranked_short(order: &[u64; 292], n: usize, ranks: &mut [u32; 16])
    requires { n ≤ types.tokens-NEAR }
{
    // The bytes of a node's shape say how many leaves lie at each depth.
    let (mut keys, mut shapes, mut head) = (*order, [1u64; 292], 0);
    'joins: while head + 1 < n {
        let key = (keys[head] & !SYMBOL).wrapping_add(keys[head + 1] & !SYMBOL);
        let shape = shapes[head].wrapping_add(shapes[head + 1]);
        head += 1;
        let mut at = head;
        'lighter: while at + 1 < n && keys[at + 1] < key {
            (keys[at], shapes[at]) = (keys[at + 1], shapes[at + 1]);
            at += 1;
        }
        (keys[at], shapes[at]) = (key, (shape << 8).wrapping_add(shape >> 56 << 56));
    }
    let (shape, mut len) = (shapes[head].to_le_bytes(), 0);
    'depths: while len < 8 {
        ranks[len] = shape[len] as u32;
        len += 1;
    }
}

/// Codes that were cut take too much of the space. One of the longest goes under a shorter one, until they fit.
fn fit(ranks: &mut [u32; 16], most: usize)
    requires { (1 ≤ most) × (most ≤ 15) }
{
    let (mut len, mut total) = (1, 0u32);
    'space: while len <= most {
        total = total.wrapping_add(ranks[len] << (most - len));
        len += 1;
    }
    let mut times = total.saturating_sub(1 << most);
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

/// Sets the length of each symbol's code, where `lengths` are 0. If no symbol occurs, the first gets a code.
pub(crate) fn code_lengths(counts: &[u32], is_short: bool, lengths: &mut [u8])
    requires { length counts.now ≤ types.tokens-NEAR }
{
    let (mut keys, mut order, mut ranks) = ([0u64; 292], [NONE | SYMBOL; 292], [0u32; 16]);
    let n = found(counts, &mut keys);
    spread(&keys, n, &mut order);
    sort(&mut order, n);
    if n < 2 {
        ranks[1] = 1;
    } else if is_short {
        ranked_short(&order, n, &mut ranks);
        fit(&mut ranks, 7);
    } else {
        let mut firsts = [0u16; 292];
        join(&order, n, &mut keys, &mut firsts);
        ranked(n, &firsts, &mut ranks);
        fit(&mut ranks, 15);
    }
    let (mut len, mut at) = (15, 0);
    'lengths: while len > 0 {
        let end = (at + ranks[len] as usize % 512).min(292);
        'symbols: while at < end {
            let symbol = (!order[at] & SYMBOL) as usize;
            if symbol < lengths.len() {
                lengths[symbol] = len as u8;
            }
            at += 1;
        }
        len -= 1;
    }
}
