// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The input and output of the programs `compress` and `decompress`.

#![never_panics]

use std::io;

ghost { from Rattle.cli.specs.Filter use Exits, NoneFailed, OnCourse, ReadAll };
ghost { from Rattle.std.specs.System.Io use Own, bytes_in };

/// The exit statuses.
const DONE: u8 = 0;
pub const CALL_FAILED: u8 = 1;
pub const INVALID: u8 = 2;

const INPUT: u32 = 0;
const OUTPUT: u32 = 1;

/// Each read has so much room, since a pipe or a socket of packets drops what doesn't fit.
const ROOM: usize = 1 << 18;

/// The input's buffer grows at least so much, since growing copies it.
/// New pages take no memory until they are touched.
const LEAST_GROWTH: usize = 1 << 28;

pub fn read_input() -> Option<Vec<u8>>
    requires io { [] ≡ io.old }
    always io { Own (OnCourse λ _ _. ⊥) io.log }
    ensures io { elim result [ Some input ↦ specs.Moved io.new input [] × ReadAll io.new | None ↦ ¬ NoneFailed io.new ] }
{
    let mut buffer = Vec::zeroed(2 * ROOM);
    let mut filled = 0;
    loop {
        if buffer.len() - filled < ROOM {
            buffer.extend_zeroed(filled.max(LEAST_GROWTH));
            continue;
        }
        let Ok(count) = io::read(INPUT, &mut buffer[filled..]) else {
            return None
        };
        if count == 0 {
            buffer.truncate(filled);
            return Some(buffer);
        }
        filled += count;
    }
}

/// Gives the exit status. A write may take only some of the bytes.
pub fn write_output(output: &[u8]) -> u8
    requires io { specs.Moved io.old (bytes_in 0 io.old) [] × ReadAll io.old }
    always io { Own (OnCourse λ read wrote. (read ≡ bytes_in 0 io.old) × (wrote ≡ output.now)) io.log }
    ensures io { Exits (λ read wrote. (result ≡ 0) × (read ≡ bytes_in 0 io.old) × (wrote ≡ output.now)) io.new result }
{
    let mut waiting = output;
    while waiting.len() > 0 {
        let Ok(count) = io::write(OUTPUT, waiting) else {
            return CALL_FAILED
        };
        waiting = &waiting[count..];
    }
    DONE
}
