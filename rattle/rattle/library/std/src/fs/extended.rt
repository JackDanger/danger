// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `statx`, which also says when a file was created.

use crate::fs::Metadata;
use crate::fs::status::STATUS_BYTES;
use crate::io::{self, Errno, Error};
use crate::os::linux;

/// The descriptor is the file itself, and not a directory to look in.
pub(super) const AT_EMPTY_PATH: u32 = 0x1000;
pub(super) const AT_SYMLINK_NOFOLLOW: u32 = 0x100;

/// All that `stat` gives, and the time of creation.
const WANTED: u32 = 0xfff;

const NOT_PERMITTED: u16 = 1;
const NOT_IMPLEMENTED: u16 = 38;

/// `None` if the kernel or a sandbox doesn't offer the call.
#[partial]
#[unconfined]
pub(super) fn status(directory: u32, path: &[u8], flags: u32) -> Option<Result<Metadata, Errno>>
    requires { specs.linux.is_string path.now ≡ true }
    panics_only_if { ⊥ }
{
    let mut status = [0; 256];
    match io::decode(linux::statx(directory, path, flags, WANTED, &mut status)) {
        Ok(_) => {
            let whole: &[u8] = &status;
            Some(Ok(Metadata::of_extended(whole.split_at(STATUS_BYTES).0)))
        }
        Err(Errno(NOT_PERMITTED | NOT_IMPLEMENTED)) => None,
        Err(errno) => Some(Err(errno)),
    }
}

pub(super) fn described(answer: Result<Metadata, Errno>) -> io::Result<Metadata> {
    match answer {
        Ok(status) => Ok(status),
        Err(errno) => Err(Error::from_errno(errno)),
    }
}
