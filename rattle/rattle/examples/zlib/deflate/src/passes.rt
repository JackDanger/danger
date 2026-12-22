// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The search by one table in passes over a stretch: hash every place, look each up, find the next place with a
//! candidate from each, and follow those. The first and the third are in AVX-512.

use crate::one_table::{Table, hash};
use crate::{LONGEST, REACH, STRETCH};
use blocks::Blocks;
use bytes::{extend_match, load128, match16};
use core::slice::chunk_at_mut;

ghost { from Rattle.deflate.specs.Labels use turn };
ghost {
  from RattleAssembly.Mnemonics use
    add, cmp, eax, imm, indexed, jb, jne, label, machine_code, mov, r8, rax, rcx, rdi, rdx, ret,
    rsi, sub, valignd, vmovdqa32, vmovdqu32, vmovdqu64, vpaddd, vpaddq, vpbroadcastd, vpbroadcastq,
    vpermb, vpminud, vpmovzxbw, vpmovzxdq, vpmovzxwd, vpmullq, vpslld, vpsrld, vpsubd, vzeroupper,
    ymm1, ymm13, ymm2, zmm0, zmm1, zmm12, zmm13, zmm14, zmm15, zmm2, zmm3, zmm4, zmm5, zmm6, zmm7
};

/// So many bytes come before a stretch in its window.
const BEHIND: usize = REACH + 1;

/// The hash of each place from `from` on.
asm fn hash_pass(data: &[u8], from: usize, key: u64, hashes: &mut [u64; STRETCH])
    requires { from + types.STRETCH + 56 ≤ length data.now }
    ensures { hashes.new ≡ specs.hash_pass data.now from key }
    for "x86-64-v4+vbmi2+vnni+vpopcntdq" {
        machine_code [
            -- `data` is at rdi, `from` in rdx, `key` in rcx and `hashes` at r8. Lane k of zmm1 gets k.
            mov rax (imm 0x0706_0504_0302_0100),
            vpbroadcastq zmm2 rax,
            vpmovzxbw zmm1 ymm2,
            vpmovzxwd zmm1 ymm1,
            vpmovzxdq zmm1 ymm1,
            -- Lane k of zmm2 gets the bytes k to k + 7, which pick a word.
            mov rax (imm 0x0101_0101_0101_0101),
            vpbroadcastq zmm3 rax,
            vpmullq zmm3 zmm3 zmm1,
            vpaddq zmm2 zmm2 zmm3,
            -- zmm1 has eight places, zmm3 the key and zmm4 the step. rax counts up to STRETCH.
            vpbroadcastq zmm3 rdx,
            vpaddq zmm1 zmm1 zmm3,
            vpbroadcastq zmm3 rcx,
            mov rax (imm 8),
            vpbroadcastq zmm4 rax,
            add rdi rdx,
            mov rax (imm 0),

          label turn,
            vpermb zmm0 zmm2 (indexed rdi rax 1 0),
            vpmullq zmm0 zmm0 zmm3,
            vpaddq zmm0 zmm0 zmm1,
            vmovdqu64 (indexed r8 rax 8 0) zmm0,
            vpaddq zmm1 zmm1 zmm4,
            add rax (imm 8),
            cmp rax (imm 1024),
            jb turn,
            vzeroupper,
            ret
        ]
    }
{
    let mut i = 0;
    'places: while i < STRETCH {
        hashes[i] = hash(data, from + i, key);
        i += 1;
    }
}

/// For each place, the next one whose distance is in reach, above 16 bits, and where that leads in the window.
/// If there is none within 16 places, it gives the place after those, and a lead that is no greater than it.
asm fn next_pass(distances: &[u32; STRETCH], next: &mut [u32; STRETCH])
    ensures { next.new ≡ specs.next_pass distances.now }
    for "x86-64-v4+vbmi2+vnni+vpopcntdq" {
        machine_code [
            -- `distances` is at rdi, `next` at rsi, and rax is the place. Lane k of zmm13 starts as
            -- (STRETCH + k) * 0x1_0001 + 0x8000, which is made two lanes at a time.
            mov rax (imm 0x0706_0504_0302_0100),
            vpbroadcastq zmm13 rax,
            vpmovzxbw zmm13 ymm13,
            vpmovzxwd zmm13 ymm13,
            vpmovzxdq zmm13 ymm13,
            mov rax (imm 0x2_0002),
            vpbroadcastd zmm12 eax,
            vpmullq zmm13 zmm13 zmm12,
            mov rax (imm 0x0401_8401_0400_8400),
            vpbroadcastq zmm12 rax,
            vpaddq zmm13 zmm13 zmm12,
            -- zmm12 takes it 16 places back, zmm14 has 0x8000 and zmm15 has -1.
            mov rax (imm 0x10_0010),
            vpbroadcastd zmm12 eax,
            mov rax (imm 0x8000),
            vpbroadcastd zmm14 eax,
            mov rax (imm 0xffff_ffff),
            vpbroadcastd zmm15 eax,
            -- What `least` starts as.
            mov rax (imm 0x400_0400),
            vpbroadcastd zmm4 eax,
            vmovdqa32 zmm5 zmm4,
            vmovdqa32 zmm6 zmm4,
            vmovdqa32 zmm7 zmm4,
            mov rax (imm 1024),

          label turn,
            sub rax (imm 16),
            vpsubd zmm13 zmm13 zmm12,
            -- The candidates of 16 places.
            vpaddd zmm0 zmm15 (indexed rdi rax 4 0),
            vpminud zmm0 zmm0 zmm14,
            vpsrld zmm1 zmm0 15,
            vpslld zmm1 zmm1 20,
            vpaddd zmm1 zmm1 zmm13,
            vpsubd zmm0 zmm1 zmm0,
            -- The least of 2, 4, 8 and 16 from each place, since none after those is less. zmm4 to zmm7 have those
            -- of the last turn.
            valignd zmm1 zmm4 zmm0 1,
            vmovdqa32 zmm4 zmm0,
            vpminud zmm0 zmm0 zmm1,
            valignd zmm1 zmm5 zmm0 2,
            vmovdqa32 zmm5 zmm0,
            vpminud zmm0 zmm0 zmm1,
            valignd zmm1 zmm6 zmm0 4,
            vmovdqa32 zmm6 zmm0,
            vpminud zmm0 zmm0 zmm1,
            valignd zmm1 zmm7 zmm0 8,
            vmovdqa32 zmm7 zmm0,
            vpminud zmm0 zmm0 zmm1,
            vmovdqu32 (indexed rsi rax 4 0) zmm0,
            -- The flags are still those of `sub`.
            jne turn,
            vzeroupper,
            ret
        ]
    }
{
    let (mut i, mut least) = (STRETCH, STRETCH as u32 * 0x1_0001);
    'places: while i > 0 {
        i -= 1;
        let back = distances[i].wrapping_sub(1);
        least = least.min(
            i as u32 * 0x1_0001
                + if back < 0x8000 {
                    0x8000 - back
                } else {
                    0x10_0000
                },
        );
        next[i] = least;
    }
}

/// Takes apart what `next_pass` gave for a place.
#[inline(always)]
fn next_from(next: &[u32; STRETCH], i: usize) -> (usize, usize)
    requires { (i < types.STRETCH) × (distances : List ℕ) × (next.now ≡ specs.next_pass distances) }
    ensures soon { (i ≤ result.0) × (result.0 ≤ i + 16) × (result.0 ≤ types.STRETCH) }
    ensures leads { (result.1 ≤ result.0 + types.REACH) × (result.0 ≡ i → i < result.1) }
{
    ((next[i] / 0x1_0000) as usize, (next[i] % 0x1_0000) as usize)
}

#[derive(Drop)]
pub(crate) struct Passes {
    hashes: [u64; STRETCH],
    distances: [u32; STRETCH],
    next: [u32; STRETCH],
    literals: [u8; STRETCH + 16],
}

impl Passes {
    pub(crate) fn new() -> Passes {
        Passes {
            hashes: [0; STRETCH],
            distances: [0; STRETCH],
            next: [0; STRETCH],
            literals: [0; STRETCH + 16],
        }
    }

    #[inline(always)]
    fn look_up_eight(&mut self, from: usize, table: &mut Table)
        requires { from + 8 ≤ types.STRETCH }
        ensures { self.new.next ≡ self.old.next }
    {
        let mut i = 0;
        'places: while i < 8 {
            self.distances[from + i] = table.swap(self.hashes[from + i]);
            i += 1;
        }
    }

    #[inline(never)]
    fn look_up(&mut self, mut from: usize, table: &mut Table) {
        let mut table = table.reborrow();
        'places: while from <= STRETCH - 8 {
            self.look_up_eight(from, &mut table);
            from += 8;
        }
    }

    /// Hashes and looks up the stretch at `start`.
    pub(crate) fn begin(&mut self, data: &[u8], start: usize, table: &mut Table)
        requires { start + 2 * types.STRETCH ≤ length data.now }
    {
        hash_pass(data, start, table.key, &mut self.hashes);
        self.look_up(0, table);
    }

    /// Finds tokens from `at` to the end of the stretch at `start` or beyond, and returns where they end. If
    /// it goes on, it begins the next stretch meanwhile, which fills the time that a match waits for memory.
    #[inline(never)]
    pub(crate) fn finish(
        &mut self,
        data: &[u8],
        start: usize,
        at: usize,
        goes_on: bool,
        table: &mut Table,
        blocks: &mut Blocks,
    ) -> usize
        requires ready { specs.Ready blocks.old data.now at (start + types.STRETCH + 9) }
        requires inside { specs.IsBegun data.now start at }
        requires more { goes_on ≡ true → start + 3 * types.STRETCH ≤ length data.now }
        ensures passed { specs.Passed blocks.old blocks.new (start + types.STRETCH) result }
        ensures near { result < start + 2 * types.STRETCH }
    {
        next_pass(&self.distances, &mut self.next);
        let mut ahead = STRETCH;
        if goes_on {
            hash_pass(data, start + STRETCH, table.key, &mut self.hashes);
            ahead = 0;
        }
        let (window, mut i, mut count) = (data.split_at(start - BEHIND).1, at - start, 0);
        let mut held = table.reborrow();
        'places: while i < STRETCH {
            let (place, from) = next_from(&self.next, i);
            let literals = load128(window, BEHIND + i);
            blocks.run(literals, place - i, window[BEHIND + place - 1]);
            *chunk_at_mut(&mut self.literals, count) = literals;
            (i, count) = (place, count + (place - i));
            if place < from {
                let len = match16(window, BEHIND + i, from);
                let len = if len < 16 {
                    len
                } else {
                    extend_match(window, BEHIND + i, from, 16, LONGEST)
                };
                if len >= 4 {
                    blocks.repeat(BEHIND + i - from, len);
                    i += len;
                } else {
                    blocks.literal(window[BEHIND + i]);
                    i += 1;
                }
            }
            if ahead <= STRETCH - 8 {
                self.look_up_eight(ahead, &mut held);
                ahead += 8;
            }
        }
        self.look_up(ahead, table);
        blocks.see_all(&self.literals[..count]);
        start + i
    }
}
