// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Changing a file's owner and group. `None` leaves one as it is.

use crate::fs::AsPath;
use crate::fs::system::{to_string, to_unit};
use crate::io;
use crate::os::fd::{AsFd, AsRawFd};
use crate::os::linux;

const UNCHANGED: u32 = 0xffff_ffff;

#[partial]
#[never_panics]
#[unconfined]
pub fn chown<P: AsPath + Drop>(path: P, owner: Option<u32>, group: Option<u32>) -> io::Result<()> {
    let path = to_string(path)?;
    to_unit(linux::chown(path.as_slice(), owner.unwrap_or(UNCHANGED), group.unwrap_or(UNCHANGED)))
}

#[partial]
#[never_panics]
#[unconfined]
pub fn fchown<F: AsFd + Drop>(file: F, owner: Option<u32>, group: Option<u32>) -> io::Result<()> {
    let descriptor = file.as_fd().as_raw_fd().cast_unsigned();
    to_unit(linux::fchown(descriptor, owner.unwrap_or(UNCHANGED), group.unwrap_or(UNCHANGED)))
}

/// Like `chown`, but it changes a symbolic link itself.
#[partial]
#[never_panics]
#[unconfined]
pub fn lchown<P: AsPath + Drop>(path: P, owner: Option<u32>, group: Option<u32>) -> io::Result<()> {
    let path = to_string(path)?;
    to_unit(linux::lchown(path.as_slice(), owner.unwrap_or(UNCHANGED), group.unwrap_or(UNCHANGED)))
}
