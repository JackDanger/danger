// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Compression and decompression of whole buffers, in the zlib format (RFC 1950).
//! The caller gives the room for the output. Both still allocate their tables, and may abort when memory runs out.

#![total]

pub use codec::Error;
use bytes::put;
use checksum::adler32;
use codec::{deflate, inflate};

ghost { from Rattle.common.types use Error };
ghost { use Rattle.format.specs.Zlib as twin };

/// The room that `compress` needs for `len` bytes. No stream that it writes is longer.
pub fn compress_bound(len: usize) -> usize
    requires { 2 * len < 2 ^ usize_bits }
    ensures { result ≡ twin.stored_size len }
{
    6 + len + 5 * (len / 65535 + 1)
}

/// Writes the stream at the start of `out`, and gives its length. It may change the rest of `out`.
/// Level 0 only stores, and higher levels, up to 10, take longer and usually give fewer bytes.
/// The header names the largest window, since some decoders hold a stream to the one that it names.
pub fn compress(data: &[u8], level: u8, out: &mut [u8]) -> usize
    requires { twin.stored_size (length data.now) ≤ length out.old }
    ensures decodes { twin.decode (take result out.new) ≡ Some data.now }
    ensures short { result ≤ twin.stored_size (length data.now) }
    ensures window { take 1 (take result out.new) ≡ [ 0x78 ] }
{
    let (head, body) = out.split_at_mut(2);
    head.copy_from_slice(&[CMF, flg(level)]);
    let len = deflate(data, level, body);
    put(body, len, &trailer(data));
    2 + len + 4
}

/// Writes the data at the start of `out`, and gives its length. It may change the rest of `out`.
/// The data may be 1032 times as large as the stream.
pub fn decompress(stream: &[u8], out: &mut [u8]) -> Result<usize, Error>
    ensures {
        elim result [
          | Ok n ↦ (n ≤ length out.new) × (twin.decode stream.now ≡ Some (take n out.new))
          | Err Error.Invalid ↦ twin.decode stream.now ≡ None
          | Err Error.TooSmall ↦ (all : List ℕ) → twin.decode stream.now ≡ Some all → length out.new < length all
        ]
    }
{
    let &[cmf, flg, ref body @ ..] = stream else {
        return Err(Error::Invalid)
    };
    if !is_header(cmf, flg) {
        return Err(Error::Invalid);
    }
    let (len, used) = inflate(body, out)?;
    if &body[used..] != trailer(&out[..len]).as_slice() {
        return Err(Error::Invalid);
    }
    Ok(len)
}

/// Deflate, with a window of 32 KiB.
const CMF: u8 = 0x78;

/// FLEVEL, as zlib sets it, and FCHECK.
fn flg(level: u8) -> u8
    ensures { twin.is_header 0x78 result ≡ true }
{
    match level {
        0..=1 => 0x01,
        2..=5 => 0x5e,
        6 => 0x9c,
        _ => 0xda,
    }
}

fn is_header(cmf: u8, flg: u8) -> bool
    ensures { result ≡ twin.is_header cmf flg }
{
    cmf % 16 == 8 && cmf / 16 <= 7 && (cmf as u32 * 256 + flg as u32) % 31 == 0 && flg / 32 % 2 == 0
}

fn trailer(data: &[u8]) -> [u8; 4]
    ensures { result ≡ twin.trailer data.now }
{
    adler32(data).to_be_bytes()
}
