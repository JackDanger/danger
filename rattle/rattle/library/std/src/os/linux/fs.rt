// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A file's status, by the names of the fields of `struct stat`.

use crate::fs::Metadata;
use crate::os::unix::fs::MetadataExt as Unix;

pub trait MetadataExt {
    fn st_dev(&self) -> u64;
    fn st_ino(&self) -> u64;
    fn st_mode(&self) -> u32;
    fn st_nlink(&self) -> u64;
    fn st_uid(&self) -> u32;
    fn st_gid(&self) -> u32;
    fn st_rdev(&self) -> u64;
    fn st_size(&self) -> u64;
    fn st_atime(&self) -> i64;
    fn st_atime_nsec(&self) -> i64;
    fn st_mtime(&self) -> i64;
    fn st_mtime_nsec(&self) -> i64;
    fn st_ctime(&self) -> i64;
    fn st_ctime_nsec(&self) -> i64;
    fn st_blksize(&self) -> u64;
    fn st_blocks(&self) -> u64;
}

impl MetadataExt for Metadata {
    fn st_dev(&self) -> u64 {
        Unix::dev(self)
    }

    fn st_ino(&self) -> u64 {
        Unix::ino(self)
    }

    fn st_mode(&self) -> u32 {
        Unix::mode(self)
    }

    fn st_nlink(&self) -> u64 {
        Unix::nlink(self)
    }

    fn st_uid(&self) -> u32 {
        Unix::uid(self)
    }

    fn st_gid(&self) -> u32 {
        Unix::gid(self)
    }

    fn st_rdev(&self) -> u64 {
        Unix::rdev(self)
    }

    fn st_size(&self) -> u64 {
        Unix::size(self)
    }

    fn st_atime(&self) -> i64 {
        Unix::atime(self)
    }

    fn st_atime_nsec(&self) -> i64 {
        Unix::atime_nsec(self)
    }

    fn st_mtime(&self) -> i64 {
        Unix::mtime(self)
    }

    fn st_mtime_nsec(&self) -> i64 {
        Unix::mtime_nsec(self)
    }

    fn st_ctime(&self) -> i64 {
        Unix::ctime(self)
    }

    fn st_ctime_nsec(&self) -> i64 {
        Unix::ctime_nsec(self)
    }

    fn st_blksize(&self) -> u64 {
        Unix::blksize(self)
    }

    fn st_blocks(&self) -> u64 {
        Unix::blocks(self)
    }
}
