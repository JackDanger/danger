// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A count from a call at an offset is within the buffer.

use std::fs::File;
use std::fs::logged::Logged;

#[never_panics]
pub fn bytes_read<'a>(file: &mut File, buffer: &'a mut [u8]) -> &'a [u8]
    requires { specs.MayDo File-ghosts.allows file.old.session (specs.IsReadAt file.old.descriptor (length buffer.old) 0) }
{
    let count = file.read_at(buffer, 0).unwrap_or(0);
    buffer.split_at(count).0
}

#[never_panics]
pub fn bytes_left<'a>(file: &mut File, bytes: &'a [u8]) -> &'a [u8]
    requires { specs.MayDo File-ghosts.allows file.old.session (specs.IsWriteAt file.old.descriptor bytes.now 0) }
{
    let Ok(count) = file.write_at(bytes, 0) else {
        return bytes;
    };
    bytes.split_at(count).1
}
