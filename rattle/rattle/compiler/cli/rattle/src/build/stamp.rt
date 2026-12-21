// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Noticing that something else has written a file.

use std::fs::Metadata;
use std::io;
use std::os::unix::fs::MetadataExt;

/// It stays the same when the file is renamed. It misses a write in place that keeps the size and comes
/// within one tick of the file system's clock.
#[derive(Clone, Copy, PartialEq)]
pub struct Stamp {
    inode: u64,
    links: u64,
    size: u64,
    seconds: i64,
    nanoseconds: i64,
}

impl Stamp {
    #[never_panics]
    pub fn of(file: io::Result<Metadata>) -> Option<Stamp> {
        let file = file.ok()?;
        Some(Stamp {
            inode: file.ino(),
            links: file.nlink(),
            size: file.size(),
            seconds: file.mtime(),
            nanoseconds: file.mtime_nsec(),
        })
    }
}
