// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The executable file.

use crate::assembler::little_endian;
use std::alloc::out_of_memory;

ghost { from Rattle.exprc.specs.Assembler use bytes_of };
ghost { from Rattle.exprc.specs.Elf use Fits, Parses, flatMap };
ghost { from Rattle.exprc.specs.Process use as_bytes };

/// The file has its own stack. It ends where Linux starts to place movable programs.
pub const STACK_TOP: u64 = 0x5555_5555_4000;

const BASE: u64 = 0x40_0000;
const PAGE: u64 = 4096;
const FILE_HEADER: u64 = 64;
const SEGMENT_HEADER: u64 = 56;
const HEADERS: u64 = FILE_HEADER + 2 * SEGMENT_HEADER;

const ET_EXEC: u64 = 2;
const EM_X86_64: u64 = 62;
const PT_LOAD: u64 = 1;
const READ_EXECUTE: u64 = 0b101;
const READ_WRITE: u64 = 0b110;

/// A file that doesn't end below its stack counts as running out of memory.
pub fn elf(code: &[u8]) -> Vec<u8>
    ensures {
        (head : List ℕ) × (stack : ℕ) × (result ≡ head ++ code.now)
        × (length head ≡ types.elf-HEADERS)
        × Fits (length result) stack
        × Parses result stack
    }
{
    if code.len() as u64 > STACK_TOP {
        out_of_memory();
    }
    let size = HEADERS + code.len() as u64;
    // Whole pages, with room for one push for each byte of the file
    let stack = (8 * size / PAGE + 1) * PAGE;
    if BASE + size + stack > STACK_TOP {
        out_of_memory();
    }

    let mut file = header(size, stack);
    file.extend_from_slice(code);
    file
}

fn header(size: u64, stack: u64) -> Vec<u8>
    requires { Fits size stack }
    ensures size { length result ≡ types.elf-HEADERS }
    ensures parses {
        (code : List ℕ) → length (result ++ code) ≡ size → Parses (result ++ code) stack
    }
{
    // 64-bit, little-endian, version 1
    let mut out = vec![0x7F, b'E', b'L', b'F', 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    fields(&mut out, 2, &[ET_EXEC, EM_X86_64]);
    // The version again
    fields(&mut out, 4, &[1]);
    // The entry point, where the segments are listed, no sections and no flags
    fields(&mut out, 8, &[BASE + HEADERS, FILE_HEADER, 0]);
    fields(&mut out, 4, &[0]);
    // The headers' sizes, two segments and no sections
    fields(&mut out, 2, &[FILE_HEADER, SEGMENT_HEADER, 2, 0, 0, 0]);

    // Each segment's offset, two addresses, sizes in the file and in memory, and alignment
    fields(&mut out, 4, &[PT_LOAD, READ_EXECUTE]);
    fields(&mut out, 8, &[0, BASE, BASE, size, size, PAGE]);
    fields(&mut out, 4, &[PT_LOAD, READ_WRITE]);
    fields(
        &mut out,
        8,
        &[0, STACK_TOP - stack, STACK_TOP - stack, 0, stack, PAGE],
    );
    out
}

/// Numbers that take `width` bytes each.
fn fields(out: &mut Vec<u8>, width: u8, mut values: &[u64])
    ensures {
        (bytes : List ℕ) × (out.new ≡ out.old ++ bytes)
        × (as_bytes bytes ≡ flatMap (bytes_of width) values.now)
    }
{
    while let [first, rest @ ..] = values {
        little_endian(out, width, *first);
        values = rest;
    }
}
