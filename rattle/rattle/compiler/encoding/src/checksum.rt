// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The hash at the end of a file.

ghost { use Rattle.encoding.specs.Checksum as spec };
ghost { from RattleLemmas.Digits use read_le };
ghost { from RattleLemmas.Lists use get_or_zero as slice_index };
ghost { from RattleLemmas.Widths use w64 };

// Any two different odd numbers with well mixed bits would do.

const FOR_WORD: u64 = 0xd6b1_4c93_7e25_a8f7;

const FOR_STATE: u64 = 0x8f3a_d52c_69e4_1b7d;

const BLOCK_BYTES: usize = 32;

type Block = [u8; BLOCK_BYTES];

/// One for each word of a block. None waits for another, so the processor runs them side by side.
#[derive(Clone, Copy)]
struct Lanes(u64, u64, u64, u64);

pub fn hash(bytes: &[u8]) -> u64
    ensures { result ≡ spec.hash_of bytes.now }
{
    let (blocks, rest) = bytes.as_chunks::<BLOCK_BYTES>();
    let mut lanes = Lanes(FOR_STATE, FOR_STATE, FOR_STATE, FOR_STATE);
    for block in blocks {
        lanes = after(lanes, block);
    }

    let Lanes(first, second, third, fourth) = after(lanes, &padded(rest));
    let length = bytes.len() as u64;
    mix(mix(mix(mix(length, first), second), third), fourth)
}

#[inline(always)]
fn after(lanes: Lanes, block: &Block) -> Lanes
    ensures first { result.field-0 ≡ spec.mix lanes.field-0 (read_le w64 block.now 0) }
    ensures second { result.field-1 ≡ spec.mix lanes.field-1 (read_le w64 block.now 8) }
    ensures third { result.field-2 ≡ spec.mix lanes.field-2 (read_le w64 block.now 16) }
    ensures fourth { result.field-3 ≡ spec.mix lanes.field-3 (read_le w64 block.now 24) }
{
    Lanes(
        mix(lanes.0, word_at(block, 0)),
        mix(lanes.1, word_at(block, 8)),
        mix(lanes.2, word_at(block, 16)),
        mix(lanes.3, word_at(block, 24)),
    )
}

#[inline(always)]
fn word_at(block: &Block, start: usize) -> u64
    requires { start + 8 ≤ 32 }
    ensures { result ≡ read_le w64 block.now start }
{
    u64::from_le_bytes([
        block[start],
        block[start + 1],
        block[start + 2],
        block[start + 3],
        block[start + 4],
        block[start + 5],
        block[start + 6],
        block[start + 7],
    ])
}

#[inline(always)]
pub(crate) fn mix(state: u64, word: u64) -> u64
    ensures { result ≡ spec.mix state word }
{
    (state ^ word.wrapping_mul(FOR_WORD))
        .rotate_left(29)
        .wrapping_mul(FOR_STATE)
}

/// The bytes, and then zeros.
fn padded(bytes: &[u8]) -> Block
    requires { length bytes.now < 32 }
    ensures { (index : ℕ) → slice_index result index ≡ slice_index bytes.now index }
{
    let mut block = [0; BLOCK_BYTES];
    for index in 0..bytes.len() {
        block[index] = bytes[index];
    }
    block
}
