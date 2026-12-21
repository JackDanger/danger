// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `round_trip TEXT` compresses the text at each level, and decompresses it again.
//! Its verdict claims only that it ends, with status 0. It may abort when memory runs out.

#![total]

use zip::{compress, compress_bound, decompress};

fn round_trip(data: &[u8], level: u8) -> Option<Vec<u8>>
    ensures { result ≡ Some data.now }
{
    let mut stream = Vec::zeroed(compress_bound(data.len()));
    let len = compress(data, level, &mut stream);
    let mut back = Vec::zeroed(data.len());
    let len = decompress(&stream[..len], &mut back).ok()?;
    back.truncate(len);
    Some(back)
}

fn comes_back(data: &[u8], level: u8) -> bool
    ensures { result ≡ true }
{
    match round_trip(data, level) {
        Some(back) => back.as_slice() == data,
        None => false,
    }
}

fn main() -> u8
    ensures { result ≡ 0 }
{
    let mut arguments = std::env::args();
    let _path = arguments.next_bytes();
    let data = arguments.next_bytes().unwrap_or(b"");
    let mut level = 0;
    while level <= 10 {
        if !comes_back(data, level) {
            return 1;
        }
        level += 1;
    }
    0
}
