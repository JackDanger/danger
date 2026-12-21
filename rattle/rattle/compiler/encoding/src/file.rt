// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Whole files. The two public contracts here are the round trip.

ghost { from Rattle.encoding.specs.File use checksum_of, payload_of, read_all, read_file };
ghost { from Rattle.encoding.specs.Primitives use list_of };
ghost { from Rattle.std.specs.Collections.Hashed use referent as option_copied };
ghost { from RattleLemmas.Results use result_ok };

use crate::{DecodeError, DecodeErrorKind, Decoder, Encode, Encoder};
use std::sync::Arc;

/// The contents of a file that holds `value`.
pub fn to_bytes<T: Encode>(value: &T) -> Vec<u8>
    ensures { read_file T-Encode.format result ≡ Some value.now }
{
    let mut file = to_payload(value);
    let sum = checksum(&file);
    file.extend_from_slice(&sum);
    file
}

/// Fails if the checksum is wrong, as it may be after a crash, or if the bytes aren't a `T`.
///
/// A file doesn't say which type or which compiler wrote it, so the caller has to know.
pub fn from_bytes<T: Encode>(file: &[u8]) -> Result<T, DecodeError>
    ensures { result_ok result ≡ read_file T-Encode.format file.now }
{
    read_all(Decoder::new(strip_checksum(file)?))
}

/// Like [`from_bytes`], for what follows `start`. The value's [`crate::SharedBytes`] stay in the file.
pub fn from_shared_bytes<T: Encode>(file: &Arc<Vec<u8>>, start: usize) -> Result<T, DecodeError>
    requires { start ≤ length file.now }
    ensures { result_ok result ≡ read_file T-Encode.format (drop start file.now) }
{
    let payload = strip_checksum(file.as_slice().split_at(start).1)?;
    read_all(Decoder::sharing(file, start, start + payload.len()))
}

/// Like [`to_bytes`] with no checksum, for a part of a file that has one.
pub fn to_payload<T: Encode>(value: &T) -> Vec<u8>
    ensures { read_all T-Encode.format result ≡ Some value.now }
{
    let mut out = Encoder::new();
    value.encode(&mut out);
    out.into_bytes()
}

pub fn from_payload<T: Encode>(payload: &[u8]) -> Result<T, DecodeError>
    ensures { result_ok result ≡ read_all T-Encode.format payload.now }
{
    read_all(Decoder::new(payload))
}

/// The same, and it keeps the bytes in place of copies.
pub fn from_shared_payload<T: Encode>(payload: &Arc<Vec<u8>>) -> Result<T, DecodeError>
    ensures { result_ok result ≡ read_all T-Encode.format payload.now }
{
    read_all(Decoder::sharing(payload, 0, payload.len()))
}

fn read_all<T: Encode>(mut input: Decoder<'_>) -> Result<T, DecodeError>
    ensures { result_ok result ≡ read_all T-Encode.format input }
{
    let value = T::decode(&mut input)?;
    if input.len() == 0 {
        Ok(value)
    } else {
        Err(input.error(DecodeErrorKind::TrailingBytes))
    }
}

/// What [`to_bytes`] gives for a list of these.
pub fn list_to_bytes<T: Encode>(items: &[T], room: usize) -> Vec<u8>
    ensures { read_file (list_of T-Encode.format) result ≡ Some items.now }
{
    let mut out = Encoder::with_room(room);
    out.write_list(items);

    let mut file = out.into_bytes();
    let sum = checksum(&file);
    file.extend_from_slice(&sum);
    file
}

pub fn list_from_bytes<T: Encode>(file: &[u8]) -> Result<Vec<T>, DecodeError>
    ensures { (result_ok result) ≡ read_file (list_of T-Encode.format) file.now }
{
    let mut input = Decoder::new(strip_checksum(file)?);
    let items = input.read_list()?;
    if input.len() == 0 {
        Ok(items)
    } else {
        Err(input.error(DecodeErrorKind::TrailingBytes))
    }
}

/// For a file with a layout of its own.
pub fn with_checksum(mut payload: Vec<u8>) -> Vec<u8> {
    let sum = checksum(&payload);
    payload.extend_from_slice(&sum);
    payload
}

pub fn strip_checksum(file: &[u8]) -> Result<&[u8], DecodeError>
    ensures { option_copied (result_ok result) ≡ payload_of file.now }
{
    let (payload, sum) = file.split_at(file.len().saturating_sub(8));
    if sum == checksum(payload) {
        Ok(payload)
    } else {
        Err(DecodeError::new(DecodeErrorKind::BadChecksum, payload.len()))
    }
}

/// The one that a file ends with, as a number.
pub fn stored_checksum(file: &[u8]) -> u64 {
    let mut sum = 0u64;
    for index in file.len().saturating_sub(8)..file.len() {
        sum = sum.wrapping_mul(256) | file[index] as u64;
    }
    sum
}

pub fn checksum(payload: &[u8]) -> [u8; 8]
    ensures { result ≡ checksum_of payload.now }
{
    crate::checksum::hash(payload).to_le_bytes()
}
