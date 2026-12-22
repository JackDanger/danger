// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `sized SIZE` is `decompress` with room for `SIZE` bytes, and exits with 3 if that is too small.
//! It may abort when memory runs out.

use zip::{Error, decompress};

fn main() -> u8
    always io { ⊤ }
{
    let size = std::env::args().nth(1).unwrap().parse().unwrap();
    let Some(stream) = cli::read_input() else {
        return cli::CALL_FAILED
    };
    let mut data = Vec::zeroed(size);
    match decompress(&stream, &mut data) {
        Ok(len) => {
            data.truncate(len);
            cli::write_output(&data)
        }
        Err(Error::Invalid) => cli::INVALID,
        Err(Error::TooSmall) => 3,
    }
}
