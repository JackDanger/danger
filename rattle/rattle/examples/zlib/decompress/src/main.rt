// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `decompress`, from standard input to standard output.
//! It exits with 0, with 1 if a read or a write fails, or with 2 if the stream is invalid.
//! It may abort when memory runs out.

#![never_panics]

use zip::{Error, decompress};

ghost { from Rattle.cli.specs.Filter use Exits, OnCourse };
ghost { use Rattle.format.specs.Zlib as twin };
ghost { from Rattle.std.specs.System.Io use Own, all_calls };

fn main() -> u8
    always io { Own (OnCourse λ stream output. twin.decode stream ≡ Some output) io.log }
    ensures io {
        Exits
          (λ stream output. elim (twin.decode stream) [
            | Some decoded ↦ (result ≡ 0) × (output ≡ decoded)
            | None ↦ (result ≡ 2) × (output ≡ [])
          ])
          (all_calls io.log)
          result
    }
{
    let Some(stream) = cli::read_input() else {
        return cli::CALL_FAILED
    };
    let Some(output) = decode(&stream) else {
        return cli::INVALID
    };
    cli::write_output(&output)
}

/// No stream gives more bytes than this for each of its own.
const MOST_RATIO: usize = 1032;

/// The stream doesn't record the data's size, so this starts again with twice the room until it has enough.
#[total]
fn decode(stream: &[u8]) -> Option<Vec<u8>>
    ensures { result ≡ twin.decode stream.now }
{
    let most = stream.len().saturating_mul(MOST_RATIO);
    let mut room = stream.len().saturating_mul(4).saturating_add(1 << 16);
    'tries: loop {
        let mut data = Vec::zeroed(room.min(most));
        match decompress(stream, &mut data) {
            Ok(len) => {
                data.truncate(len);
                return Some(data);
            }
            Err(Error::TooSmall) if room < most => room = room.saturating_mul(2),
            Err(_) => return None,
        }
    }
}
