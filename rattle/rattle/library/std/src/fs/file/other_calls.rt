// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A file's other system calls, which are proved by hand. Each returns Linux's answer.

use crate::fs::File;
use crate::intrinsics;
use crate::io::{self, Errno};

pub(super) const SEEK_SET: u32 = 0;
pub(super) const SEEK_CUR: u32 = 1;
pub(super) const SEEK_END: u32 = 2;

const EOVERFLOW: u16 = 75;

impl File {
    #[partial]
    pub(super) fn call_sync(&mut self) -> isize
        requires {
            specs.fs.MayDo File-ghosts.allows self.old.session (specs.control.IsSync self.old.descriptor)
        }
        ensures {
            specs.control.Did self.old self.new (specs.control.IsSync self.old.descriptor)
              λ call. specs.linux.Gave call [] result
        }
        panics_only_if { ⊥ }
    {
        unsafe { intrinsics::fsync(self.descriptor) }
    }

    #[partial]
    pub(super) fn call_data_sync(&mut self) -> isize
        requires {
            specs.fs.MayDo File-ghosts.allows self.old.session (specs.control.IsDataSync self.old.descriptor)
        }
        ensures {
            specs.control.Did self.old self.new (specs.control.IsDataSync self.old.descriptor)
              λ call. specs.linux.Gave call [] result
        }
        panics_only_if { ⊥ }
    {
        unsafe { intrinsics::fdatasync(self.descriptor) }
    }

    #[partial]
    pub(super) fn call_resize(&mut self, size: usize) -> isize
        requires {
            specs.fs.MayDo File-ghosts.allows self.old.session (specs.control.IsResize self.old.descriptor size)
        }
        ensures {
            specs.control.Did self.old self.new (specs.control.IsResize self.old.descriptor size)
              λ call. specs.linux.Gave call [] result
        }
        panics_only_if { ⊥ }
    {
        unsafe { intrinsics::ftruncate(self.descriptor, size) }
    }

    #[partial]
    pub(super) fn call_seek(&mut self, offset: usize, origin: u32) -> isize
        requires {
            specs.fs.MayDo File-ghosts.allows self.old.session (specs.control.IsSeek self.old.descriptor offset origin)
        }
        ensures {
            specs.control.Did self.old self.new (specs.control.IsSeek self.old.descriptor offset origin)
              λ call. specs.linux.Gave call [] result
        }
        panics_only_if { ⊥ }
    {
        unsafe { intrinsics::lseek(self.descriptor, offset, origin) }
    }

    #[partial]
    pub(super) fn call_read_at(&mut self, buffer: &mut [u8], offset: usize) -> isize
        requires {
            specs.fs.MayDo File-ghosts.allows self.old.session
              (specs.control.IsReadAt self.old.descriptor (length buffer.old) offset)
        }
        ensures {
            specs.control.Did self.old self.new (specs.control.IsReadAt self.old.descriptor (length buffer.old) offset)
              λ call. specs.linux.Gave call [ (buffer.old, buffer.new) ] result
        }
        panics_only_if { ⊥ }
    {
        let start = buffer.as_mut_ptr();
        let len = buffer.len();
        let start: *mut u8 = io::start_for(start, len);
        unsafe { intrinsics::pread64(self.descriptor, start, len, offset) }
    }

    #[partial]
    pub(super) fn call_write_at(&mut self, bytes: &[u8], offset: usize) -> isize
        requires {
            specs.fs.MayDo File-ghosts.allows self.old.session
              (specs.control.IsWriteAt self.old.descriptor bytes.now offset)
        }
        ensures {
            specs.control.Did self.old self.new (specs.control.IsWriteAt self.old.descriptor bytes.now offset)
              λ call. specs.linux.Gave call [] result
        }
        panics_only_if { ⊥ }
    {
        let start = bytes.as_ptr();
        let len = bytes.len();
        let start: *const u8 = io::start_for(start, len);
        unsafe { intrinsics::pwrite64(self.descriptor, start, len, offset) }
    }

    #[partial]
    pub(super) fn call_read_entries(&mut self, buffer: &mut [u8], size: u32) -> isize
        requires allowed {
            specs.fs.MayDo File-ghosts.allows self.old.session (specs.control.IsListing self.old.descriptor size)
        }
        requires not_empty { 0 < size }
        requires is_size { length buffer.old ≡ size }
        ensures {
            specs.control.Did self.old self.new (specs.control.IsListing self.old.descriptor size)
              λ call. specs.linux.Gave call [ (buffer.old, buffer.new) ] result
        }
        panics_only_if { ⊥ }
    {
        let start = buffer.as_mut_ptr();
        unsafe { intrinsics::getdents64(self.descriptor, start, size) }
    }
}

pub(super) fn to_count(answer: isize) -> io::Result<usize>
    requires { specs.io.IsAnswer answer }
    ensures { result ≡ specs.io.decode Ok Err answer }
{
    io::described(io::decode(answer))
}

pub(super) fn to_unit(answer: isize) -> io::Result<()>
    requires { specs.io.IsAnswer answer }
    ensures { result ≡ specs.paths.done (λ error. error) answer }
{
    match to_count(answer) {
        Ok(_) => return Ok(()),
        Err(error) => return Err(error),
    }
}

pub(super) fn to_position(answer: isize) -> io::Result<usize>
    ensures { result ≡ specs.control.position answer }
{
    if answer < -4095 {
        return Err(io::Error::from_errno(Errno(EOVERFLOW)));
    }
    to_count(answer)
}
