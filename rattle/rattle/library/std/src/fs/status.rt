// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use core::marker::Model;

use crate::fmt::{self, Debug, Formatter};
use crate::fs::{FileType, Permissions};
use crate::io::{self, Error, message};
use crate::os::unix::fs::MetadataExt;
use crate::time::SystemTime;

/// The size of an x86-64 `struct stat`.
pub(super) const STATUS_BYTES: usize = 144;

/// Bits 12 to 15 of a mode are the kind of file.
pub(super) const REGULAR: u32 = 8;
pub(super) const DIRECTORY: u32 = 4;

/// `STATX_BTIME`
const HAS_CREATED: u32 = 0x800;

/// What Linux said of a file.
#[derive(Clone, Drop)]
pub struct Metadata {
    device: u64,
    inode: u64,
    mode: u32,
    size: u64,
    modified_seconds: i64,
    modified_nanoseconds: i64,
    changed_seconds: i64,
    changed_nanoseconds: i64,
    others: Others,
}

/// What no contract sees.
#[derive(Clone, Copy)]
struct Others {
    links: u64,
    owner: u32,
    group: u32,
    special_device: u64,
    block_size: u64,
    blocks: u64,
    accessed_seconds: i64,
    accessed_nanoseconds: i64,
    /// Seconds and nanoseconds.
    created: Option<(i64, u32)>,
}

impl Others {
    fn of(bytes: &[u8]) -> Others
        requires { length bytes.now ≡ 144 }
    {
        Others {
            links: u64_at(bytes, 16),
            owner: u32_at(bytes, 28),
            group: u32_at(bytes, 32),
            special_device: u64_at(bytes, 40),
            block_size: u64_at(bytes, 56),
            blocks: u64_at(bytes, 64),
            accessed_seconds: i64_at(bytes, 72),
            accessed_nanoseconds: i64_at(bytes, 80),
            created: None,
        }
    }
}

impl Model for Metadata {
    ghost Value = { specs.status.Status };
    ghost Metadata = {
        λ device inode mode size modified_seconds modified_nanoseconds changed_seconds changed_nanoseconds _. record {
          device = device;
          inode = inode;
          mode = mode;
          size = size;
          modified = record { seconds = modified_seconds; nanoseconds = modified_nanoseconds };
          changed = record { seconds = changed_seconds; nanoseconds = changed_nanoseconds };
        }
    };
}

impl Metadata {
    pub(super) fn of(bytes: &[u8]) -> Metadata
        requires { length bytes.now ≡ 144 }
        ensures { result ≡ specs.status.status_of bytes.now }
    {
        let device = u64_at(bytes, 0);
        let inode = u64_at(bytes, 8);
        let mode = u32_at(bytes, 24);
        let size = u64_at(bytes, 48);
        let modified_seconds = i64_at(bytes, 88);
        let modified_nanoseconds = i64_at(bytes, 96);
        let changed_seconds = i64_at(bytes, 104);
        let changed_nanoseconds = i64_at(bytes, 112);

        Metadata {
            device,
            inode,
            mode,
            size,
            modified_seconds,
            modified_nanoseconds,
            changed_seconds,
            changed_nanoseconds,
            others: Others::of(bytes),
        }
    }

    /// From the start of a `struct statx`.
    pub(super) fn of_extended(bytes: &[u8]) -> Metadata
        requires { length bytes.now ≡ 144 }
    {
        let has_created = u32_at(bytes, 0) & HAS_CREATED != 0;
        let others = Others {
            links: u32_at(bytes, 16) as u64,
            owner: u32_at(bytes, 20),
            group: u32_at(bytes, 24),
            special_device: device(u32_at(bytes, 128), u32_at(bytes, 132)),
            block_size: u32_at(bytes, 4) as u64,
            blocks: u64_at(bytes, 48),
            accessed_seconds: i64_at(bytes, 64),
            accessed_nanoseconds: u32_at(bytes, 72) as i64,
            created: if has_created { Some((i64_at(bytes, 80), u32_at(bytes, 88))) } else { None },
        };

        Metadata {
            device: device(u32_at(bytes, 136), u32_at(bytes, 140)),
            inode: u64_at(bytes, 32),
            mode: u32_at(bytes, 28) & 0xffff,
            size: u64_at(bytes, 40),
            modified_seconds: i64_at(bytes, 112),
            modified_nanoseconds: u32_at(bytes, 120) as i64,
            changed_seconds: i64_at(bytes, 96),
            changed_nanoseconds: u32_at(bytes, 104) as i64,
            others,
        }
    }

    pub fn is_file(&self) -> bool
        ensures { result ≡ specs.status.is_file self.now }
    {
        self.mode / 0x1000 % 16 == REGULAR
    }

    pub fn is_dir(&self) -> bool
        ensures { result ≡ specs.status.is_directory self.now }
    {
        self.mode / 0x1000 % 16 == DIRECTORY
    }

    pub fn len(&self) -> u64
        ensures { result ≡ self.now.size }
    {
        self.size
    }

    pub fn is_symlink(&self) -> bool {
        self.file_type().is_symlink()
    }

    pub fn file_type(&self) -> FileType {
        FileType(self.mode / 0x1000 % 16)
    }

    pub fn permissions(&self) -> Permissions {
        Permissions { mode: self.mode }
    }

    pub fn modified(&self) -> io::Result<SystemTime> {
        Ok(SystemTime::from_unix(self.modified_seconds, self.modified_nanoseconds.cast_unsigned()))
    }

    pub fn accessed(&self) -> io::Result<SystemTime> {
        Ok(SystemTime::from_unix(self.others.accessed_seconds, self.others.accessed_nanoseconds.cast_unsigned()))
    }

    /// Not every file system keeps this.
    pub fn created(&self) -> io::Result<SystemTime> {
        match self.others.created {
            Some((seconds, nanoseconds)) => Ok(SystemTime::from_unix(seconds, nanoseconds as u64)),
            None => Err(Error::with_message(message!(Unsupported, "creation time is not available for the filesystem"))),
        }
    }
}

impl Debug for Metadata {
    #[partial]
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.debug_struct("Metadata")
            .field("file_type", &self.file_type())
            .field("permissions", &self.permissions())
            .field("len", &self.size)
            .finish_non_exhaustive()
    }
}

impl MetadataExt for Metadata {
    ghost status = { λ it. it };

    fn dev(&self) -> u64 {
        self.device
    }

    fn ino(&self) -> u64 {
        self.inode
    }

    fn mode(&self) -> u32 {
        self.mode
    }

    fn size(&self) -> u64 {
        self.size
    }

    fn mtime(&self) -> i64 {
        self.modified_seconds
    }

    fn mtime_nsec(&self) -> i64 {
        self.modified_nanoseconds
    }

    fn ctime(&self) -> i64 {
        self.changed_seconds
    }

    fn ctime_nsec(&self) -> i64 {
        self.changed_nanoseconds
    }

    fn nlink(&self) -> u64 {
        self.others.links
    }

    fn uid(&self) -> u32 {
        self.others.owner
    }

    fn gid(&self) -> u32 {
        self.others.group
    }

    fn rdev(&self) -> u64 {
        self.others.special_device
    }

    fn blksize(&self) -> u64 {
        self.others.block_size
    }

    fn blocks(&self) -> u64 {
        self.others.blocks
    }

    fn atime(&self) -> i64 {
        self.others.accessed_seconds
    }

    fn atime_nsec(&self) -> i64 {
        self.others.accessed_nanoseconds
    }
}

/// As `struct stat` has it.
fn device(major: u32, minor: u32) -> u64 {
    let (major, minor) = (major as u64, minor as u64);
    major >> 12 << 44 | minor >> 8 << 20 | (major & 0xfff) << 8 | minor & 0xff
}

fn u32_at(bytes: &[u8], start: usize) -> u32
    requires { start + 4 ≤ 144 × (length bytes.now ≡ 144) }
    ensures { result ≡ specs.status.u32_at bytes.now start }
{
    let first = bytes[start];
    let second = bytes[start + 1];
    let third = bytes[start + 2];
    let fourth = bytes[start + 3];

    first as u32 + second as u32 * 0x100 + third as u32 * 0x1_0000 + fourth as u32 * 0x100_0000
}

fn u64_at(bytes: &[u8], start: usize) -> u64
    requires { start + 8 ≤ 144 × (length bytes.now ≡ 144) }
    ensures { result ≡ specs.status.u64_at bytes.now start }
{
    let low = u32_at(bytes, start);
    let high = u32_at(bytes, start + 4);

    low as u64 + high as u64 * 0x1_0000_0000
}

fn i64_at(bytes: &[u8], start: usize) -> i64
    requires { start + 8 ≤ 144 × (length bytes.now ≡ 144) }
    ensures { result ≡ specs.status.signed (specs.status.u64_at bytes.now start) }
{
    let bits = u64_at(bytes, start);
    if bits < 0x8000_0000_0000_0000 {
        return bits as i64;
    }

    -1 - (0xffff_ffff_ffff_ffff - bits) as i64
}
