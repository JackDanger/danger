// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A file with its claim's leave for every read, write and seek. It is like the other permits.

use core::marker::Owns;
use crate::fs::File;
use crate::fs::file::other_calls::{SEEK_CUR, SEEK_END, SEEK_SET, to_position};
use crate::intrinsics;
use crate::io::{self, Error, SeekFrom, message};

pub struct AnyAccess {
    descriptor: u32,
}

unsafe impl<level l> Owns for AnyAccess logic l {
    ghost allows: { specs.fs.Ends → specs.fs.Model → Type l };

    ghost Value = { specs.fs.OpenFile };

    ghost decode = { specs.owning_files.decode_file };

    ghost definition = { specs.owning_access.access_definition Self-mir AnyAccess-ghosts.allows };
}

impl AnyAccess {
    pub(crate) fn new(file: File) -> AnyAccess
        requires agree { specs.fs.Agree File-ghosts.allows AnyAccess-ghosts.allows }
        requires allowed {
            specs.fs.MayGoOn File-ghosts.allows file.session (specs.access.IsAnyAccess file.descriptor)
        }
        ensures { result ≡ file }
    {
        let descriptor = file.descriptor;
        intrinsics::forget(file);
        AnyAccess { descriptor }
    }

    pub(crate) fn into_file(self) -> File
        requires { specs.fs.Agree AnyAccess-ghosts.allows File-ghosts.allows }
        ensures same { result ≡ self }
        ensures allowed {
            specs.fs.MayGoOn File-ghosts.allows self.session (specs.access.IsAnyAccess self.descriptor)
        }
    {
        let descriptor = self.descriptor;
        intrinsics::forget(self);
        File { descriptor }
    }
}

impl Drop for AnyAccess {
    fn drop(&mut self);
}

impl File {
    #[partial]
    pub(crate) fn seek_once(&mut self, position: SeekFrom) -> io::Result<u64>
        requires { specs.fs.MayDo File-ghosts.allows self.old.session (specs.access.IsAnySeek self.old.descriptor) }
        ensures { specs.access.SeeksOnce usize_bits self.old position result self.new }
        panics_only_if { ⊥ }
    {
        let (offset, origin) = for_linux(position);
        if offset > usize::MAX as u64 {
            let message = message!(InvalidInput, "the offset doesn't fit in a word");
            return Err(Error::with_message(message));
        }
        match to_position(self.call_seek(offset as usize, origin)) {
            Ok(position) => return Ok(position as u64),
            Err(error) => return Err(error),
        }
    }
}

fn for_linux(position: SeekFrom) -> (u64, u32)
    ensures { (result.0 ≡ specs.access.offset_of position) × (result.1 ≡ specs.access.origin_of position) }
{
    match position {
        SeekFrom::Start(offset) => (offset, SEEK_SET),
        SeekFrom::End(offset) => (offset.cast_unsigned(), SEEK_END),
        SeekFrom::Current(offset) => (offset.cast_unsigned(), SEEK_CUR),
    }
}
