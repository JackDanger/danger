// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The build id, by which debuggers and profilers match an executable with its symbols.

use super::SymbolTable;
use super::format::{NT_GNU_BUILD_ID, put_u32s, put_u64s};
use crate::Rope;
use crate::section::Sizes;
use pool::Pool;
use std::hash::{FoldHasher, Hasher};

const PIECE_BYTES: usize = 32 << 10;

/// A fast hash of what is loaded, and of the symbols. It isn't cryptographic.
#[partial]
pub fn compute(sizes: &Sizes, entry: u64, body: &Rope, symbols: &SymbolTable, pool: &Pool) -> u64 {
    let mut hasher = FoldHasher::default();
    hasher.write_u64(entry);
    hasher.write_u64(sizes.locals_end());
    hasher.write_u64(sizes.align());
    hash_rope(&mut hasher, body, pool);
    hash_rope(&mut hasher, &symbols.entries, pool);
    hash_rope(&mut hasher, &symbols.names, pool);
    hasher.finish()
}

/// Hashes pieces of a fixed size in parallel, so the result doesn't depend on where batches end.
/// A hole counts by its place and size.
#[partial]
fn hash_rope(hasher: &mut FoldHasher, rope: &Rope, pool: &Pool) {
    let pieces = pieces_of(rope);
    for hash in pool.map(&pieces, |piece| hash_piece(piece)) {
        hasher.write_u64(hash);
    }

    let mut stored: u64 = 0;
    for run in rope.runs() {
        let (bytes, zeros) = run.parts();
        stored = stored.wrapping_add(bytes.len() as u64);
        if zeros > 0 {
            hasher.write_u64(stored);
            hasher.write_u64(zeros as u64);
        }
    }
}

/// Each piece is the parts of the runs that make it up.
#[partial]
fn pieces_of(rope: &Rope) -> Vec<Vec<&[u8]>> {
    let mut pieces = Vec::new();
    let mut piece = Vec::new();
    let mut room = PIECE_BYTES;

    for run in rope.runs() {
        let mut rest = run.parts().0;
        while rest.len() >= room {
            let (part, after) = rest.split_at(room);
            piece.push(part);
            pieces.push(piece);

            piece = Vec::new();
            room = PIECE_BYTES;
            rest = after;
        }
        piece.push(rest);
        room -= rest.len();
    }

    pieces.push(piece);
    pieces
}

fn hash_piece(parts: &[&[u8]]) -> u64 {
    if let [whole] = parts {
        return hash_bytes(whole);
    }

    let mut bytes = Vec::with_capacity(PIECE_BYTES);
    for part in parts {
        bytes.extend_from_slice(part);
    }
    hash_bytes(&bytes)
}

fn hash_bytes(bytes: &[u8]) -> u64 {
    let mut hasher = FoldHasher::default();
    hasher.write(bytes);
    hasher.finish()
}

pub fn note(build_id: u64) -> Vec<u8> {
    let mut note = Vec::new();
    put_u32s(&mut note, &[4, 8, NT_GNU_BUILD_ID]); // The sizes of the owner and the id.
    note.extend_from_slice(b"GNU\0");
    put_u64s(&mut note, &[build_id]);
    note
}
