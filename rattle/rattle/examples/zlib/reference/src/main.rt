// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Runs `format::decode` on many streams, each after its length in four bytes.
//! It writes each output in the same way, or four bytes 0xFF for a refusal.

#![dialect(Rust)]

fn decode_each(mut streams: &[u8]) -> Vec<u8> {
    let mut answers = Vec::new();
    while let [a, b, c, d, more @ ..] = streams {
        let (stream, more) = more.split_at(u32::from_le_bytes([*a, *b, *c, *d]) as usize);
        match format::decode(stream) {
            Some(out) => {
                answers.extend_from_slice(&(out.len() as u32).to_le_bytes());
                answers.extend_from_slice(&out);
            }
            None => answers.extend_from_slice(&[0xFF; 4]),
        }
        streams = more;
    }
    answers
}

fn main() -> u8
    always io { ⊤ }
{
    let Some(streams) = cli::read_input() else {
        return cli::CALL_FAILED
    };
    cli::write_output(&decode_each(&streams))
}
