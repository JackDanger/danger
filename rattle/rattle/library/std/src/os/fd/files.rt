// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Between a `File` and its descriptor.

use core::mem;
use crate::fs::File;
use crate::io;
use crate::os::fd::{FromRawFd, IntoRawFd, OwnedFd, RawFd};

impl File {
    /// Another handle on the same open file, which shares its position.
    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn try_clone(&self) -> io::Result<File> {
        Ok(adopt(OwnedFd::copy_of(self.descriptor())?))
    }
}

#[partial]
#[never_panics]
#[unconfined]
fn adopt(owned: OwnedFd) -> File {
    File::adopt(owned.into_raw_fd().cast_unsigned())
}

impl From<OwnedFd> for File {
    #[partial]
    #[never_panics]
    #[unconfined]
    fn from(owned: OwnedFd) -> File {
        adopt(owned)
    }
}

impl From<File> for OwnedFd {
    fn from(file: File) -> OwnedFd {
        OwnedFd { descriptor: file.into_raw_fd().cast_unsigned() }
    }
}

impl FromRawFd for File {
    #[partial]
    #[unconfined]
    unsafe fn from_raw_fd(descriptor: RawFd) -> File {
        adopt(unsafe { OwnedFd::from_raw_fd(descriptor) })
    }
}

impl IntoRawFd for File {
    fn into_raw_fd(self) -> RawFd {
        let descriptor = self.descriptor();
        mem::forget(self);
        descriptor.cast_signed()
    }
}
