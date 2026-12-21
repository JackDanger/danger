// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `compress [0..10]`, from standard input to standard output.
//! It exits with 0, or with 1 if a read or a write fails. It may abort when memory runs out.

#![never_panics]

use zip::{compress, compress_bound};

ghost { from Rattle.cli.specs.Filter use Exits, OnCourse };
ghost { from Rattle.std.specs.System.Io use Own, all_calls };

fn main() -> u8
    always io { Own (OnCourse specs.Compresses) io.log }
    ensures io { Exits (λ input stream. (result ≡ 0) × specs.Compresses input stream) (all_calls io.log) result }
{
    let Some(input) = cli::read_input() else {
        return cli::CALL_FAILED
    };
    cli::write_output(&encode(&input, level()))
}

#[total]
fn encode(input: &[u8], level: u8) -> Vec<u8>
    ensures { specs.Compresses input.now result }
{
    let mut stream = Vec::zeroed(compress_bound(input.len()));
    let len = compress(input, level, &mut stream);
    stream.truncate(len);
    stream
}

/// It is 6 unless the first argument is another.
fn level() -> u8 {
    let mut arguments = std::env::args();
    let _path = arguments.next_bytes();
    match arguments.next_bytes() {
        Some(&[digit @ b'0'..=b'9']) => digit - b'0',
        Some(b"10") => 10,
        _ => 6,
    }
}
