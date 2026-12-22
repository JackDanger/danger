// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The plan of a whole part in passes, for processors with wide vectors: measure each place's link, choose among it
//! and the links of the next places, lengthen the long matches, and add up the costs from the end.

use crate::links::{Links, PART};
use crate::planned::{COSTS, HERE, HIGH, STEPS, cover, least, longest, priced, tag};
use crate::prices::{CLASSES, DOWN, LENGTHS, SHORTER};
use crate::{LONGEST, REACH};
use bytes::{load64, match8, match32};
use core::simd::prelude::*;
use core::slice::chunk_at_mut;

ghost { from Rattle.deflate.specs.Labels use turn };
ghost {
  from RattleAssembly.Mnemonics use
    add, at, cmp, eax, imm, indexed, jb, label, machine_code, mov, movzx, r8, rax, rcx, rdi, rdx,
    ret, rsi, vinserti32x4, vmovdqa64, vmovdqu, vmovdqu64, vpaddd, vpandd, vpandnd, vpbroadcastd,
    vpermb, vpermd, vpermi2d, vpermt2b, vpermt2d, vplzcntd, vplzcntq, vpmaxud, vpmovdw, vpmovzxwd,
    vpshufb, vpslld, vpsllvd, vpsrld, vpsubd, vpxorq, vzeroupper, word, xmm1, xmm2, ymm1, ymm2,
    ymm6, zmm0, zmm1, zmm16, zmm17, zmm18, zmm19, zmm2, zmm20, zmm21, zmm22, zmm23, zmm24, zmm25,
    zmm26, zmm27, zmm3, zmm4, zmm5, zmm6
};

/// Which bytes `measure` picks: 16 for each of four places, the upper 8 of those turned round, and two counts.
/// There a 1 picks a byte that is 0.
const PICKS: [u8; 160] = [
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12,
    13, 14, 15, 16, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 3, 4, 5, 6, 7, 8, 9,
    10, 11, 12, 13, 14, 15, 16, 17, 18, 0, 1, 2, 3, 4, 5, 6, 7, 15, 14, 13, 12, 11, 10, 9, 8, 0, 1,
    2, 3, 4, 5, 6, 7, 15, 14, 13, 12, 11, 10, 9, 8, 0, 1, 2, 3, 4, 5, 6, 7, 15, 14, 13, 12, 11, 10,
    9, 8, 0, 1, 2, 3, 4, 5, 6, 7, 15, 14, 13, 12, 11, 10, 9, 8, 1, 1, 8, 0, 1, 1, 24, 16, 1, 1, 40,
    32, 1, 1, 56, 48, 1, 1, 72, 64, 1, 1, 88, 80, 1, 1, 104, 96, 1, 1, 120, 112,
];

/// The lanes of two vectors in turn.
const PAIRS: [u32; 32] = [
    0, 16, 1, 17, 2, 18, 3, 19, 4, 20, 5, 21, 6, 22, 7, 23, 8, 24, 9, 25, 10, 26, 11, 27, 12, 28,
    13, 29, 14, 30, 15, 31,
];

/// For each place a key. Its low 16 bits say how near its link is. The next byte counts the bits that match from
/// there on, and the top byte those that match before. The part starts at `REACH + 8`.
asm fn measure(window: &[u8], nears: &[u16; PART], picks: &[u8; 160], keys: &mut [u32; PART])
    requires window { types.links-PART + 65536 + 16 ≤ length window.now }
    requires picks { picks.now ≡ types.wide_plan-PICKS }
    ensures { keys.new ≡ specs.measure window.now nears.now }
    for "x86-64-v4+vbmi2+vnni+vpopcntdq" {
        machine_code [
            -- `window` is at rdi, which moves on with the index rcx. `nears` is at rdx, and `keys` at r8.
            -- `picks`, at rcx first, goes to zmm4, zmm5 and ymm6. REACH is 0x8000, and PART is 4096.
            vmovdqu64 zmm4 (at rcx 0),
            vmovdqu64 zmm5 (at rcx 64),
            vmovdqu ymm6 (at rcx 128),
            mov rcx (imm 0),

          label turn,
            -- Compare 16 bytes around each of four links with those around their places.
            movzx eax (word (indexed rdx rcx 2 0)),
            vmovdqu xmm1 (indexed rdi rax 1 0),
            movzx eax (word (indexed rdx rcx 2 2)),
            vinserti32x4 zmm1 zmm1 (indexed rdi rax 1 1) 1,
            movzx eax (word (indexed rdx rcx 2 4)),
            vinserti32x4 zmm1 zmm1 (indexed rdi rax 1 2) 2,
            movzx eax (word (indexed rdx rcx 2 6)),
            vinserti32x4 zmm1 zmm1 (indexed rdi rax 1 3) 3,
            vpermb zmm3 zmm4 (at rdi 0x8000),
            vpxorq zmm1 zmm1 zmm3,
            vpshufb zmm1 zmm1 zmm5,
            vplzcntq zmm1 zmm1,
            -- The same for the next four.
            movzx eax (word (indexed rdx rcx 2 8)),
            vmovdqu xmm2 (indexed rdi rax 1 4),
            movzx eax (word (indexed rdx rcx 2 10)),
            vinserti32x4 zmm2 zmm2 (indexed rdi rax 1 5) 1,
            movzx eax (word (indexed rdx rcx 2 12)),
            vinserti32x4 zmm2 zmm2 (indexed rdi rax 1 6) 2,
            movzx eax (word (indexed rdx rcx 2 14)),
            vinserti32x4 zmm2 zmm2 (indexed rdi rax 1 7) 3,
            vpermb zmm3 zmm4 (at rdi 0x8004),
            vpxorq zmm2 zmm2 zmm3,
            vpshufb zmm2 zmm2 zmm5,
            vplzcntq zmm2 zmm2,
            -- Put the counts above how near the links are.
            vpermt2b zmm1 zmm6 zmm2,
            vpmovzxwd ymm2 (indexed rdx rcx 2 0),
            vpaddd ymm1 ymm1 ymm2,
            vmovdqu (indexed r8 rcx 4 0) ymm1,
            add rdi (imm 8),
            add rcx (imm 8),
            cmp rcx (imm 4096),
            jb turn,
            vzeroupper,
            ret
        ]
    }
{
    let mut i = 0;
    'places: while i < PART {
        let near = nears[i] as usize;
        let behind = load64(window, i + near) ^ load64(window, i + REACH);
        let ahead = load64(window, i + near + 8) ^ load64(window, i + REACH + 8);
        keys[i] = near as u32
            + 0x1_0000 * ahead.swap_bytes().leading_zeros()
            + 0x100_0000 * behind.leading_zeros();
        i += 1;
    }
}

/// A key's match, begun so many places earlier. The top bit says whether it reaches back so far. Each place adds 8
/// bits ahead and takes 8 from those behind. Of the counts, only whole bytes ahead are kept.
fn earlier(key: u32, by: u32) -> u32
    requires { by ≤ 3 }
    ensures { result ≡ specs.earlier key by }
{
    key.wrapping_add(0x8000_0000 - by * 0x7f8_0000) & 0x80f8_ffff
}

/// The same as `prices::class`, with no float.
fn class(back: u32) -> u32
    requires { back < 0x8000 }
    ensures { result ≡ specs.class back }
{
    let odd = back * 0x8000 + 0x4000;
    let zeros = odd.leading_zeros();
    (odd << zeros >> 30).wrapping_sub(zeros).wrapping_sub(zeros) % 32
}

/// For each place the step with the longest match, and also its distance less 1 with the `LONG` bit above.
/// `prices` has those of 32 classes and 16 lengths, and then what stands below a length's price.
asm fn choose(
    keys: &[u32; PART + 3],
    prices: &[u32; 64],
    pairs: &[u32; 32],
    steps: &mut [u64; PART],
    backs: &mut [u16; PART],
)
    requires { pairs.now ≡ types.wide_plan-PAIRS }
    ensures {
        (steps.new ≡ specs.choose_steps keys.now prices.now) × (backs.new ≡ specs.choose_backs keys.now prices.now)
    }
    for "x86-64-v4+vbmi2+vnni+vpopcntdq" {
        machine_code [
            -- `keys` is at rdi, `prices` at rsi, `pairs` at rdx, `steps` at rcx and `backs` at r8. rax is the index.
            -- `prices` goes to zmm16 to zmm19, and `pairs` to zmm20 and zmm21.
            vmovdqu64 zmm16 (at rsi 0),
            vmovdqu64 zmm17 (at rsi 64),
            vmovdqu64 zmm18 (at rsi 128),
            vmovdqu64 zmm19 (at rsi 192),
            vmovdqu64 zmm20 (at rdx 0),
            vmovdqu64 zmm21 (at rdx 64),
            -- zmm22 to zmm25 have what `earlier` adds for 0 to 3 places, and zmm26 has its mask.
            mov rax (imm 0x8000_0000),
            vpbroadcastd zmm22 eax,
            mov rax (imm 0x7808_0000),
            vpbroadcastd zmm23 eax,
            mov rax (imm 0x7010_0000),
            vpbroadcastd zmm24 eax,
            mov rax (imm 0x6818_0000),
            vpbroadcastd zmm25 eax,
            mov rax (imm 0x80f8_ffff),
            vpbroadcastd zmm26 eax,
            -- zmm27 masks a distance, and zmm0 has what `class` adds.
            mov rax (imm 0x7fff),
            vpbroadcastd zmm27 eax,
            mov rax (imm 0x4000),
            vpbroadcastd zmm0 eax,
            mov rax (imm 0),

          label turn,
            -- The best key is in zmm1, and its distance less 1 in zmm2.
            vpaddd zmm1 zmm22 (indexed rdi rax 4 0),
            vpaddd zmm2 zmm23 (indexed rdi rax 4 4),
            vpaddd zmm3 zmm24 (indexed rdi rax 4 8),
            vpaddd zmm4 zmm25 (indexed rdi rax 4 12),
            vpandd zmm1 zmm1 zmm26,
            vpandd zmm2 zmm2 zmm26,
            vpandd zmm3 zmm3 zmm26,
            vpandd zmm4 zmm4 zmm26,
            vpmaxud zmm1 zmm1 zmm2,
            vpmaxud zmm3 zmm3 zmm4,
            vpmaxud zmm1 zmm1 zmm3,
            vpandnd zmm2 zmm1 zmm27,
            -- The price of its class.
            vpslld zmm3 zmm2 15,
            vpaddd zmm3 zmm3 zmm0,
            vplzcntd zmm4 zmm3,
            vpsllvd zmm3 zmm3 zmm4,
            vpsrld zmm3 zmm3 30,
            vpsubd zmm3 zmm3 zmm4,
            vpsubd zmm3 zmm3 zmm4,
            vpermi2d zmm3 zmm16 zmm17,
            -- Add the price of its length, and what stands below that.
            vpsrld zmm1 zmm1 19,
            vpermd zmm4 zmm1 zmm18,
            vpermd zmm1 zmm1 zmm19,
            vpaddd zmm3 zmm3 zmm4,
            vpslld zmm2 zmm2 16,
            vpaddd zmm2 zmm2 zmm1,
            vpsrld zmm1 zmm2 16,
            vpmovdw ymm1 zmm1,
            vmovdqu (indexed r8 rax 2 0) ymm1,
            -- Pair the lower halves of the steps with the upper ones.
            vmovdqa64 zmm1 zmm2,
            vpermt2d zmm1 zmm20 zmm3,
            vpermt2d zmm2 zmm21 zmm3,
            vmovdqu64 (indexed rcx rax 8 0) zmm1,
            vmovdqu64 (indexed rcx rax 8 64) zmm2,
            add rax (imm 16),
            cmp rax (imm 4096),
            jb turn,
            vzeroupper,
            ret
        ]
    }
{
    let mut i = 0;
    'places: while i < PART {
        let (first, second) = (earlier(keys[i], 0), earlier(keys[i + 1], 1));
        let key = first
            .max(second)
            .max(earlier(keys[i + 2], 2).max(earlier(keys[i + 3], 3)));
        let (back, len) = (!key & 0x7fff, (key / 0x8_0000 % 16) as usize);
        let price = prices[class(back) as usize].wrapping_add(prices[32 + len]);
        let low = (back * 0x1_0000).wrapping_add(prices[48 + len]);
        steps[i] = low as u64 + 0x1_0000_0000 * price as u64;
        backs[i] = (low / 0x1_0000) as u16;
        i += 1;
    }
}

/// A step of 8 bytes or more has this bit until it is lengthened.
const LONG: u64 = 1 << 31;

/// A step with this bit covers as many places before it as stand above 48 bits.
const COVERS: u64 = 1 << 63;

/// Four of these in a row say which lanes to change.
static MASKS: [u64; 32] = [
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, !0, !0, !0, !0, !0, !0, !0, !0, !0, !0, !0, !0,
    !0, !0, !0, !0,
];

#[inline(always)]
fn four(s: &[u64], at: usize) -> u64x4
    requires { at + 4 ≤ length s.now }
{
    u64x4::from_slice(s.split_at(at).1.split_at(4).0)
}

/// Gives four places from `i - less` on the match at `i`, if it reaches back to them.
#[inline(always)]
fn reach_back(i: usize, less: usize, ahead: usize, behind: usize, price: u64x4, table: &mut [u64])
    requires places { (i < types.links-PART) × (3 ≤ less) × (less < 16) × (behind < 16) × (ahead < 240) }
    requires table { types.planned-TABLE ≤ length table.old }
{
    let (old, new) = (
        four(table, STEPS + i - less),
        four(table, DOWN + LONGEST - ahead - less) + price,
    );
    *chunk_at_mut(table, STEPS + i - less) = (old
        ^ (old ^ new) & four(&MASKS, 16 + behind - less)).to_array();
}

/// `cover`, four places at a time where the match has a length at each.
#[inline(always)]
fn cover_fours(first: usize, last: usize, end: usize, price: u64, table: &mut [u64])
    requires places { (last < types.links-PART) × (first ≤ last) × (last ≤ end) × (end ≤ last + types.LONGEST) }
    requires table { types.planned-TABLE ≤ length table.old }
{
    if end > first + LONGEST || last - first < 3 {
        return cover(first, last, end, price, table);
    }
    let (rest, mut i) = (u64x4::splat(table[COSTS + end].wrapping_add(price)), first);
    'fours: loop {
        let best = four(table, DOWN + LONGEST + i - end) + rest;
        *chunk_at_mut(table, COSTS + i) = (best & u64x4::splat(HIGH)).to_array();
        *chunk_at_mut(table, STEPS + i) = best.to_array();
        if i + 3 >= last {
            break;
        }
        i = (i + 4).min(last - 3);
    }
}

/// Takes the step at `i`, the same with a byte less, or a literal. Gives what the rest of the part costs then.
/// `costs` starts at most 4 places before, and goes on to the steps.
#[inline(always)]
fn settle(byte: u8, i: usize, rest: u64, prices: &[u64], costs: &mut [u64]) -> u64
    requires prices { (1 ≤ i) × (i ≤ 4) × (types.prices-PRICES ≤ length prices.now) }
    requires costs { types.planned-STEPS - types.planned-COSTS + i < length costs.old }
{
    let step = costs[STEPS - COSTS + i];
    let len = (step & 0xff) as usize;
    let (less, all) = (
        prices[SHORTER + len].wrapping_add(costs[len + i - 1]),
        costs[len + i],
    );
    let best = step.wrapping_add(if less.cast_signed() < all.cast_signed() {
        less
    } else {
        all
    });
    let best = least(best, rest.wrapping_add(prices[byte as usize]));
    costs[STEPS - COSTS + i] = best;
    costs[i] = best & HIGH;
    best & HIGH
}

/// Whether the step has the bit `COVERS`.
#[inline(always)]
fn covers(step: u64) -> bool {
    step.cast_signed() < 0
}

/// Settles each place from the end. The inner loop is unrolled by hand.
#[inline(never)]
fn add_up(window: &[u8], table: &mut [u64])
    requires { (types.planned-WINDOW ≤ length window.now) × (types.planned-TABLE ≤ length table.old) }
{
    table
        .split_at_mut(COSTS + PART)
        .1
        .split_at_mut(LONGEST + 1)
        .0
        .fill(0);
    let (mut i, mut rest) = (PART, 0);
    'places: while i > 0 {
        'fours: while i > 4 {
            let (prices, costs) = table.split_at_mut(COSTS + i - 5);
            if covers(costs[STEPS - COSTS + 4]) {
                break;
            }
            rest = settle(window[HERE + i - 1], 4, rest, prices, costs);
            if covers(costs[STEPS - COSTS + 3]) {
                i -= 1;
                break;
            }
            rest = settle(window[HERE + i - 2], 3, rest, prices, costs);
            if covers(costs[STEPS - COSTS + 2]) {
                i -= 2;
                break;
            }
            rest = settle(window[HERE + i - 3], 2, rest, prices, costs);
            if covers(costs[STEPS - COSTS + 1]) {
                i -= 3;
                break;
            }
            rest = settle(window[HERE + i - 4], 1, rest, prices, costs);
            i -= 4;
        }
        i -= 1;
        let step = table[STEPS + i];
        if step < COVERS {
            let (prices, costs) = table.split_at_mut(COSTS + i - 1);
            rest = settle(window[HERE + i], 1, rest, prices, costs);
            continue;
        }
        let (ahead, behind) = (
            ((step & 0x1ff) as usize).min(LONGEST),
            ((step >> 48 & 0xfff) as usize).min(i),
        );
        cover_fours(i - behind, i, i + ahead, step & 0xffff_ffff_0000, table);
        i -= behind;
        rest = table[COSTS + i];
    }
}

/// What `lay_out`, `measure` and `choose` leave for each place.
#[derive(Drop)]
pub(crate) struct WidePlan {
    nears: [u16; PART],
    keys: [u32; PART + 3],
    backs: [u16; PART],
}

impl WidePlan {
    pub(crate) fn new() -> WidePlan {
        WidePlan {
            nears: [0; PART],
            keys: [0; PART + 3],
            backs: [0; PART],
        }
    }

    /// Notes for each place `REACH` less the distance of its link. A link out of reach leads to the byte before.
    /// Says whether more than a few of a sample of links lead to a match.
    #[inline(never)]
    pub(crate) fn lay_out(&mut self, window: &[u8], from: usize, links: &[u16]) -> bool
        requires { (types.planned-WINDOW ≤ length window.now) × (types.links-PART ≤ length links.now) }
    {
        let (mut i, mut count) = (0, 0);
        'places: while i < PART {
            self.nears[i] = links[i]
                .wrapping_sub((from.wrapping_add(REACH + i) & 0xffff) as u16)
                .min(0x7fff);
            i += 1;
        }
        i = 0;
        'samples: while i < PART {
            count += (match8(window, HERE + i, HERE - REACH + i + self.nears[i] as usize) + 5) / 8;
            i += 15;
        }
        count > 3
    }

    /// Measures each long match in full, and gives it to the places that it reaches back to.
    /// Meanwhile it links further places of `data`.
    #[inline(never)]
    fn lengthen(
        &self,
        window: &[u8],
        data: &[u8],
        from: usize,
        depth: usize,
        links: &mut Links,
        table: &mut [u64],
    )
        requires { (types.planned-WINDOW ≤ length window.now) × (types.planned-TABLE ≤ length table.old) }
    {
        let (mut are_long, mut i) = ([0u8; 7 + PART / 8], 0);
        'bits: while i < PART / 32 {
            let backs = u16x32::from_slice(self.backs.split_at(32 * i).1.split_at(32).0);
            let bits = backs.cast::<i16>().simd_lt(i16x32::splat(0)).to_bitmask();
            *chunk_at_mut(&mut are_long, 7 + 4 * i) = (bits as u32).to_le_bytes();
            i += 1;
        }
        let mut to = PART;
        'places: while to > 0 {
            links.add_some(data);
            // A word shows at least 57 places before `to`.
            let gap = (load64(&are_long, (to - 1) / 8)
                << (to.wrapping_neg() & 7)).leading_zeros() as usize;
            if gap >= to.min(57) {
                to -= to.min(57);
                continue;
            }
            let i = to - 1 - gap;
            let (at, back, mut price) = (
                HERE + i,
                (self.backs[i] & 0x7fff) as usize,
                table[STEPS + i] ^ LONG,
            );
            let near = (load64(window, at - 8) ^ load64(window, at - 9 - back)).leading_zeros();
            let far = (load64(window, at - 16) ^ load64(window, at - 17 - back)).leading_zeros()
                + 64;
            let mut behind = ((if near == 64 { far } else { near } / 8) as usize).min(i);
            let mut ahead = 8 + match32(window, at + 8, at + 7 - back);
            // So far it compared only 16 bytes behind and 40 ahead.
            if behind >= 16 || ahead == 40 || depth > 0 {
                let best;
                (best, ahead, behind) = longest(window, from, i, back, depth, links);
                price = priced(tag(best as u32), table);
                // Other steps have 8 bits for a length.
                if behind >= 16 || ahead >= 240 {
                    table[STEPS + i] = COVERS | (behind as u64) << 48 | price | ahead as u64;
                    to = i - behind;
                    continue;
                }
            }
            let price = u64x4::splat(price);
            reach_back(i, 3, ahead, behind, price, table);
            reach_back(i, 7, ahead, behind, price, table);
            reach_back(i, 11, ahead, behind, price, table);
            reach_back(i, 15, ahead, behind, price, table);
            to = i - behind;
        }
    }

    /// Plans the part that `lay_out` was given.
    pub(crate) fn plan(
        &mut self,
        window: &[u8],
        data: &[u8],
        from: usize,
        depth: usize,
        links: &mut Links,
        table: &mut [u64],
    )
        requires { (types.planned-WINDOW ≤ length window.now) × (types.planned-TABLE ≤ length table.old) }
    {
        let (mut prices, mut i) = ([0; 64], 0);
        'prices: while i < 32 {
            prices[i] = (table[CLASSES + i].wrapping_add(i as u64) >> 32) as u32;
            let length = if i % 16 < 8 {
                table[LENGTHS + i % 16]
            } else {
                LONG
            };
            prices[32 + i] = (if i < 16 {
                length >> 32
            } else {
                length & 0xffff_ffff
            }) as u32;
            i += 1;
        }
        i = 3;
        'lengths: while i < 256 {
            table[SHORTER + i] = table[LENGTHS + i - 1].wrapping_sub(table[LENGTHS + i]);
            i += 1;
        }
        measure(
            window.split_at(HERE - REACH - 8).1,
            &self.nears,
            &PICKS,
            chunk_at_mut(&mut self.keys, 0),
        );
        choose(
            &self.keys,
            &prices,
            &PAIRS,
            chunk_at_mut(table, STEPS),
            &mut self.backs,
        );
        self.lengthen(window, data, from, depth, links, table);
        add_up(window, table);
    }
}
