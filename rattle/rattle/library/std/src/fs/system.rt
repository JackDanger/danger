// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the functions that call `os::linux` share.

use crate::fs::path::Terminated;
use crate::fs::status::STATUS_BYTES;
use crate::fs::{AsPath, Metadata};
use crate::io::{self, Error, ErrorKind, SeekFrom};
use crate::os::fd::checked;
use crate::os::linux;
use crate::vec::Vec;

/// The longest path that Linux takes or gives, with its zero.
pub(super) const PATH_BYTES: u32 = 4096;

/// Most paths fit in this, and a larger buffer takes time to clear.
pub(super) const USUAL_PATH_BYTES: u32 = 256;

/// The path as Linux takes it.
pub(super) fn to_string<P: AsPath + Drop>(path: P) -> io::Result<Vec<u8>>
    ensures { (bytes : List ℕ) → result ≡ Ok bytes → specs.linux.is_string bytes ≡ true }
{
    Terminated::of(path.as_ref().bytes()).accepted()
}

pub(super) fn to_unit(answer: isize) -> io::Result<()> {
    checked(answer)?;
    Ok(())
}

/// What a call filled.
pub(super) fn start_of(buffer: &[u8], count: usize) -> &[u8] {
    buffer.split_at(count.min(buffer.len())).0
}

/// Appends all that is left of a file.
#[partial]
#[never_panics]
#[unconfined]
pub(super) fn read_rest(file: u32, bytes: &mut Vec<u8>) -> io::Result<usize>
    ensures { specs.streams.AppendsRest tt bytes.old bytes.new result tt }
{
    match io::seek_descriptor(file, SeekFrom::Current(0)) {
        Ok(position) => read_from(file, position, bytes),
        Err(_) => io::described(io::read_to_end(file, bytes)),
    }
}

/// The same, for a file that is at this position. Its size is only a guess at how much there is.
#[partial]
#[never_panics]
#[unconfined]
pub(super) fn read_from(file: u32, position: u64, bytes: &mut Vec<u8>) -> io::Result<usize>
    ensures { specs.streams.AppendsRest tt bytes.old bytes.new result tt }
{
    let mut status = [0; STATUS_BYTES];
    if linux::fstat(file, &mut status) == 0 {
        let left = Metadata::of(&status).len().saturating_sub(position);
        let Ok(left) = usize::try_from(left) else { return Err(Error::from(ErrorKind::OutOfMemory)) };
        if bytes.try_reserve(left).is_err() {
            return Err(Error::from(ErrorKind::OutOfMemory));
        }
    }
    io::described(io::read_to_end(file, bytes))
}
