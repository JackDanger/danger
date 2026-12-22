// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! RFC 1950: what a zlib stream decodes to.
//!
//! It refuses a preset dictionary, and doesn't hold distances to the window that CINFO names.
//! Unlike zlib, it also refuses bytes after the stream.

use crate::adler32::adler32;
use crate::deflate::inflate;
use crate::parser::require;

ghost { use Rattle.format.specs.Zlib as twin };

pub fn decode(stream: &[u8]) -> Option<Vec<u8>>
    ensures { result ≡ twin.decode stream.now }
{
    let &[cmf, flg, ..] = stream else { return None };
    require(is_header(cmf, flg))?;
    let mut rest = &stream[2..];
    let out = inflate(&mut rest)?;
    require(rest == adler32(&out).to_be_bytes().as_slice())?;
    Some(out)
}

/// CM is 8, CINFO is at most 7, FCHECK holds, and FDICT is clear.
fn is_header(cmf: u8, flg: u8) -> bool
    ensures { result ≡ twin.is_header cmf flg }
{
    cmf % 16 == 8 && cmf / 16 <= 7 && (cmf as u16 * 256 + flg as u16) % 31 == 0 && flg / 32 % 2 == 0
}

/// The size of a stream that only stores the data: 6 more bytes for itself, and 5 for each block of up to 65535.
/// It allows an empty block after a full one.
pub fn stored_size(data: &[u8]) -> usize
    ensures { result ≡ twin.stored_size (length data.now) }
{
    6 + data.len() + 5 * (data.len() / 65535 + 1)
}
