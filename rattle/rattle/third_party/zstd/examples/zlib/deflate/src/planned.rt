// Copyright (c) Meta Platforms, Inc. and affiliates.
// All rights reserved.
//
// This source code is licensed under both the BSD-style license (found in the
// LICENSE file in the root directory of this source tree) and the GPLv2 (found
// in the COPYING file in the root directory of this source tree).
// You may select, at your option, one of the above-listed licenses.
// Modified by Anthropic, 2026-12-14

//! The search that plans each part of the input from its end. At each place it takes the step with
//! which the rest costs least.

use crate::links::{Links, PART};
use crate::prices::{CLASSES, Counts, DOWN, LENGTHS, NEVER, PRICES, class};
use crate::wide_plan::WidePlan;
use crate::{LONGEST, REACH, STRETCH, zeros};
use blocks::Blocks;
use bytes::{extend_match, load32, load64, match8, match16, match32, match_about, put};

/// A window has the input around a part, which starts at `HERE`. Any 16 bits plus a place of the part
/// are a place in it.
pub(crate) const HERE: usize = REACH + 16;
pub(crate) const WINDOW: usize = PART + 65536 + 24;

/// After the prices a table has what the rest of the part costs from each place, and the step to take there.
pub(crate) const COSTS: usize = PRICES + 2;
pub(crate) const STEPS: usize = COSTS + PART + 512;
pub(crate) const TABLE: usize = STEPS + PART + 512;

pub(crate) const HIGH: u64 = 0xffff_ffff_0000_0000;

/// For each place of the part, where its link leads in the window, less 8. Then for each a tag: the
/// distance less 1 above 16 bits, and its class. A link out of reach leads to the byte before.
#[inline(never)]
fn lay_out(from: usize, len: usize, links: &[u16], leads: &mut [u32])
    requires { (len ≤ types.links-PART) × (len ≤ length links.now) × (2 * types.links-PART ≤ length leads.old) }
{
    let (start, mut i) = (from & 0xffff, 0);
    'places: while i < len {
        let back = (start + i + 0xffff - links[i] as usize) & 0xffff;
        let back = if back < REACH { back } else { 0 };
        leads[i] = (HERE - 9 + i - back) as u32;
        leads[PART + i] = tag(back as u32);
        i += 1;
    }
}

#[inline(always)]
pub(crate) fn tag(back: u32) -> u32 {
    back << 16 | class(back)
}

/// A distance's price, above the distance less 1.
#[inline(always)]
pub(crate) fn priced(tag: u32, table: &[u64]) -> u64
    requires { types.planned-TABLE ≤ length table.now }
{
    table[CLASSES + (tag & 0xff) as usize].wrapping_add(tag as u64)
}

/// What the length `len - less` costs, with the rest of the part after it.
#[inline(always)]
fn cost(i: usize, len: usize, less: usize, table: &[u64]) -> u64
    requires { (i < types.links-PART) × (len < 512) × (less ≤ 2) × (types.planned-TABLE ≤ length table.now) }
{
    table[COSTS + i + len - less].wrapping_add(table[LENGTHS + len - less])
}

#[inline(always)]
pub(crate) fn least(a: u64, b: u64) -> u64 {
    if a < b { a } else { b }
}

/// The longest match at the place `i` among that at `back + 1` and `depth` links. Gives its distance
/// less 1, its length, and how many bytes of the part it reaches back.
#[inline(never)]
pub(crate) fn longest(
    window: &[u8],
    from: usize,
    i: usize,
    back: usize,
    depth: usize,
    links: &Links,
) -> (usize, usize, usize)
    requires { (types.planned-WINDOW ≤ length window.now) × (i < types.links-PART) × (back < types.REACH) }
    ensures { (result.0 < types.REACH) × (result.1 ≤ types.LONGEST) × (result.2 ≤ i) }
{
    let at = HERE + i;
    let (mut best, mut len) = (back, extend_match(window, at, at - 1 - back, 0, LONGEST));
    let here = (from & 0xffff) + i;
    let (mut place, mut nearest, mut left) = (here, 0, depth);
    'links: while left > 0 && len < LONGEST {
        place = links.before(place);
        let back = (here + 0xffff - place) & 0xffff;
        if back < nearest || back >= REACH {
            break;
        }
        if load32(window, at + len - 3) == load32(window, at + len - 4 - back) {
            let found = extend_match(window, at, at - 1 - back, 0, LONGEST);
            if found > len {
                (best, len) = (back, found);
            }
        }
        (nearest, left) = (back + 1, left - 1);
    }
    let mut behind = 0;
    'words: while behind < i {
        let differ = load64(window, at - 8 - behind) ^ load64(window, at - 9 - behind - best);
        if differ > 0 {
            behind += (differ.leading_zeros() / 8) as usize;
            break;
        }
        behind += 8;
    }
    (best, len, behind.min(i))
}

/// Plans the places from `first` to `last`, by the match that covers them and goes on to `end`.
#[inline(never)]
pub(crate) fn cover(first: usize, last: usize, end: usize, price: u64, table: &mut [u64])
    requires places { (last < types.links-PART) × (first ≤ last) × (last ≤ end) × (end ≤ last + types.LONGEST) }
    requires table { types.planned-TABLE ≤ length table.old }
{
    let whole = if end > first + LONGEST {
        end - LONGEST
    } else {
        first
    };
    let (rest, mut i) = (table[COSTS + end].wrapping_add(price), whole);
    'near: while i <= last {
        let best = table[DOWN + LONGEST + i - end].wrapping_add(rest);
        table[COSTS + i] = best & HIGH;
        table[STEPS + i] = best;
        i += 1;
    }
    let step = table[DOWN].wrapping_add(price);
    i = whole;
    'far: while i > first {
        i -= 1;
        table[COSTS + i] = table[COSTS + i + LONGEST].wrapping_add(step & HIGH);
        table[STEPS + i] = step;
    }
}

/// A match is held for as long as it reaches back, or until a place's link gives a longer one. When it
/// is `long` bytes long, it is measured in full and compared with further links.
#[inline(always)]
fn plan(
    window: &[u8],
    from: usize,
    len: usize,
    long: usize,
    has_short: bool,
    effort: &Effort,
    links: &Links,
    leads: &[u32],
    table: &mut [u64],
)
    requires window { (types.planned-WINDOW ≤ length window.now) × (len ≤ types.links-PART) }
    requires leads { 4 * types.links-PART ≤ length leads.now }
    requires table { types.planned-TABLE ≤ length table.old }
{
    let limit = if long < 8 { 1u64 << (8 * long) } else { 0 };
    table
        .split_at_mut(COSTS + len)
        .1
        .split_at_mut(LONGEST + 1)
        .0
        .fill(0);
    // Its length in bits above 20 bits, and the bits by which it reaches back.
    let mut held = 0u32;
    let (mut i, mut price, mut rest) = (len, 0, 0u64);
    'places: while i > 0 {
        i -= 1;
        let (bytes, place) = (load64(window, HERE + i), (leads[i] & 0xffff) as usize);
        let ahead = (load64(window, place + 8) ^ bytes | limit).trailing_zeros();
        let behind = (load64(window, place) ^ load64(window, HERE + i - 8)).leading_zeros();
        let (found, own) = (ahead << 20 | behind, priced(leads[PART + i], table));
        held = if held & 0xffff8 == 0 {
            0
        } else {
            held.wrapping_add((8 << 20) - 8)
        };
        price = if held < found { own } else { price };
        held = if held < found { found } else { held };
        let mut len = (held >> 23) as usize;
        if len == long {
            let (back, ahead, behind) = longest(
                window,
                from,
                i,
                (price >> 16 & 0x7fff) as usize,
                effort.depth,
                links,
            );
            price = priced(tag(back as u32), table);
            if behind > effort.cover || ahead + behind > LONGEST {
                cover(i - behind, i, i + ahead, price, table);
                i -= behind;
                (held, rest) = (0, table[COSTS + i]);
                continue;
            }
            (held, len) = ((ahead as u32) << 23 | (behind as u32) << 3, ahead);
        }
        let mut best = least(cost(i, len, 0, table), cost(i, len, 1, table));
        if has_short {
            best = least(best, cost(i, len, 2, table));
        }
        best = best.wrapping_add(price);
        if has_short {
            let len = match8(
                window,
                HERE + i,
                (leads[2 * PART + i] & 0xffff) as usize + 8,
            );
            let short = least(cost(i, len, 0, table), cost(i, len, 1, table));
            best = least(best, short.wrapping_add(priced(leads[3 * PART + i], table)));
        }
        best = least(best, rest.wrapping_add(table[(bytes & 0xff) as usize]));
        let step = best & 0xffff_ffff;
        rest = best ^ step;
        table[COSTS + i] = rest;
        table[STEPS + i] = step;
    }
}

#[inline(never)]
fn plan_long(
    window: &[u8],
    from: usize,
    len: usize,
    effort: &Effort,
    links: &Links,
    leads: &[u32],
    table: &mut [u64],
)
    requires window { (types.planned-WINDOW ≤ length window.now) × (len ≤ types.links-PART) }
    requires leads { 4 * types.links-PART ≤ length leads.now }
    requires table { types.planned-TABLE ≤ length table.old }
{
    plan(window, from, len, 8, false, effort, links, leads, table)
}

#[inline(never)]
fn plan_both(
    window: &[u8],
    from: usize,
    len: usize,
    effort: &Effort,
    links: &Links,
    leads: &[u32],
    table: &mut [u64],
)
    requires window { (types.planned-WINDOW ≤ length window.now) × (len ≤ types.links-PART) }
    requires leads { 4 * types.links-PART ≤ length leads.now }
    requires table { types.planned-TABLE ≤ length table.old }
{
    plan(
        window,
        from,
        len,
        effort.long,
        true,
        effort,
        links,
        leads,
        table,
    )
}

/// Whether more than a few of a sample of links lead to a match.
fn has_matches(window: &[u8], leads: &[u32]) -> bool
    requires { (types.planned-WINDOW ≤ length window.now) × (types.links-PART ≤ length leads.now) }
{
    let (mut i, mut count) = (0, 0);
    'samples: while i < PART {
        count += (match8(window, HERE + i, (leads[i] & 0xffff) as usize + 8) + 5) / 8;
        i += 15;
    }
    count > 3
}

/// How much of a planned match the input bears out. It has `left` bytes from `at` on.
#[inline(always)]
fn checked(data: &[u8], at: usize, left: usize, distance: usize, len: usize) -> usize
    requires { (at + left ≡ length data.now) × (distance ≤ at) }
    ensures within { (result ≤ types.LONGEST) × (at + result ≤ length data.now) }
    ensures repeats { specs.Repeats data.now at distance result }
{
    let from = at - distance;
    if left >= 16 && match16(data, at, from) >= len {
        return len;
    }
    len.min(extend_match(data, at, from, 0, left.min(LONGEST)))
}

/// Takes planned steps with no branch on their kind, away from the input's ends. It ends at `stop` or beyond, or
/// before a step that is in doubt: one that the input doesn't bear out, or whose length is 0 or 2 (`0x1fd` tests that).
#[inline(never)]
fn hurry(
    data: &[u8],
    from: usize,
    mut at: usize,
    stop: usize,
    steps: &[u64],
    blocks: &mut Blocks,
) -> usize
    requires ready { specs.Ready blocks.old data.now at stop }
    requires inside { (from ≤ at) × (types.REACH ≤ at) × (at ≤ stop) × (stop + 512 ≤ length data.now) }
    requires steps { stop + 512 ≤ from + length steps.now }
    ensures { specs.Passed blocks.old blocks.new at result × specs.Ready blocks.new data.now result stop }
{
    let mut step = steps[at - from];
    if step & 0x1fd == 0 {
        return at;
    }
    'steps: while at < stop {
        let (len, distance) = ((step & 0x1ff) as usize, (step >> 16 & 0x7fff) as usize + 1);
        // The next step is loaded first, since all else waits for it.
        step = steps[at + len - from];
        if step & 0x1fd == 0 || !holds(data, at, distance, len) {
            break;
        }
        blocks.either(data[at], distance, len);
        at += len;
    }
    at
}

/// Whether the step is a literal, or a match that the input bears out.
#[inline(always)]
fn holds(data: &[u8], at: usize, distance: usize, len: usize) -> bool
    requires { (distance ≤ at) × (at + 512 ≤ length data.now) }
    ensures { result ≡ true → (len ≤ types.LONGEST) × (1 < len → specs.Repeats data.now at distance len) }
{
    match32(data, at, at - distance).max(1) >= len
        || len <= LONGEST && match_about(data, at, at - distance, len) >= len
}

/// Takes the planned steps up to `stop` or beyond, and returns where they end.
#[inline(never)]
fn follow(
    data: &[u8],
    from: usize,
    mut at: usize,
    stop: usize,
    steps: &[u64],
    blocks: &mut Blocks,
) -> usize
    requires ready { specs.Ready blocks.old data.now at stop }
    requires inside { (from ≤ at) × (at ≤ length data.now) × (stop ≤ length data.now) }
    requires steps { stop ≤ from + length steps.now }
    ensures { specs.Passed blocks.old blocks.new stop result }
{
    'steps: while at < stop {
        let step = steps[at - from];
        let (len, distance) = ((step & 0x1ff) as usize, (step >> 16 & 0x7fff) as usize + 1);
        if len >= 3 && distance <= at {
            let len = checked(data, at, data.len() - at, distance, len);
            if len >= 3 {
                blocks.repeat(distance, len);
                at += len;
                continue;
            }
        }
        blocks.literal(data[at]);
        at += 1;
    }
    at
}

#[derive(Clone, Copy)]
pub(crate) struct Effort {
    /// By how many bytes places are linked, where literals are dear and elsewhere.
    pub(crate) keys: (u32, u32),
    /// The same for a second link, or 0.
    pub(crate) short_keys: (u32, u32),
    /// From what length on further links are tried, and how many as a rule.
    pub(crate) long: usize,
    pub(crate) depth: usize,
    /// A match that reaches back further is taken at each place that it covers.
    pub(crate) cover: usize,
}

pub(crate) fn search(data: &[u8], effort: &Effort, is_wide: bool, blocks: &mut Blocks) -> usize
    requires { specs.Fresh blocks.old data.now }
    ensures { specs.Passed blocks.old blocks.new (length data.now) result }
{
    let has_short = effort.short_keys.0 > 0;
    let (mut links, mut short_links) = (
        Links::new(data.len()),
        Links::new(if has_short { data.len() } else { 0 }),
    );
    let (mut leads, mut table) = (zeros(4 * PART), vec![NEVER; TABLE]);
    let (leads, table) = (leads.as_mut_slice(), table.as_mut_slice());
    let mut wide = if is_wide && !has_short && data.len() >= PART {
        Some(WidePlan::new())
    } else {
        None
    };
    // The window of a part near an end of the input. A rare byte stands for those before the start.
    let mut copy = vec![0xf7; WINDOW];
    let (copy, mut counts) = (copy.as_mut_slice(), Counts::new(data));
    let (mut from, mut at, mut is_dear) = (0, 0, true);
    'parts: while from < data.len() {
        let left = data.len() - from;
        let len = left.min(PART);
        let window = if from >= HERE && left >= WINDOW - HERE {
            data.split_at(from - HERE).1
        } else {
            let before = from.min(HERE);
            put(
                copy,
                HERE - before,
                data.split_at(from - before)
                    .1
                    .split_at(before + left.min(PART + 512))
                    .0,
            );
            &*copy
        };
        let was_dear = is_dear;
        if from % (4 * PART) == 2 * PART {
            is_dear = from % (64 * PART) == 2 * PART && counts.doubt() || counts.are_dear(was_dear);
        }
        // Links run ahead only in a wide plan, which has no short ones.
        let linked = if is_dear == was_dear {
            links.next
        } else {
            from - from.min(REACH)
        };
        if left > 8 {
            let to = from + len.min(left - 8);
            links.add(
                data,
                linked,
                to,
                if is_dear {
                    effort.keys.0
                } else {
                    effort.keys.1
                },
            );
            if has_short {
                short_links.add(
                    data,
                    linked,
                    to,
                    if is_dear {
                        effort.short_keys.0
                    } else {
                        effort.short_keys.1
                    },
                );
            }
        }
        // A wide plan measures every place, which doesn't pay where matches are long.
        let mut whole = if len == PART && !counts.are_few() {
            wide.as_mut()
        } else {
            None
        };
        let is_planned = if let Some(wide) = &mut whole {
            wide.lay_out(window, from, links.part(from))
        } else {
            lay_out(from, len, links.part(from), leads);
            if has_short {
                lay_out(
                    from,
                    len,
                    short_links.part(from),
                    leads.split_at_mut(2 * PART).1,
                );
            }
            len < PART
                || has_matches(
                    window,
                    leads.split_at(if has_short { 2 * PART } else { 0 }).1,
                )
        };
        if is_planned {
            counts.price(table);
            let effort = &Effort {
                depth: links.depth(from, from + len, effort.depth),
                ..*effort
            };
            if let Some(wide) = whole {
                let ahead = data.split_at(from + left.min(2 * PART + 8)).0;
                wide.plan(window, ahead, from, effort.depth, &mut links, table);
            } else if has_short {
                plan_both(window, from, len, effort, &links, leads, table);
            } else {
                plan_long(window, from, len, effort, &links, leads, table);
            }
        }
        let is_hurried = from >= REACH && left >= PART + 512 && counts.are_mixed();
        'stretches: while at < from + len {
            let stop = at + (from + len - at).min(STRETCH);
            blocks.reserve(at, stop - at);
            if is_planned {
                if is_hurried {
                    at = hurry(data, from, at, stop, table.split_at(STEPS).1, blocks);
                }
                at = follow(data, from, at, stop, table.split_at(STEPS).1, blocks);
            } else {
                blocks.literals(at, stop);
                at = stop;
            }
        }
        counts.learn(blocks);
        from += len;
    }
    at
}
