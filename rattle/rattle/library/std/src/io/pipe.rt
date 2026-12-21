// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A pipe with no name. Only an unconfined function can use an end, or drop one.

use crate::fmt::{self, Debug, Formatter};
use crate::io::{self, IoSlice, IoSliceMut, Read, Result, Write};
use crate::os::fd::{
    AsFd, AsRawFd, BorrowedFd, FromRawFd, IntoRawFd, OwnedFd, RawFd, checked, descriptor_impls,
};
use crate::os::linux;
use crate::string::String;
use crate::vec::Vec;

const O_CLOEXEC: u32 = 0x8_0000;

/// A read waits while the pipe is empty, and gives 0 once every writer is gone. A write waits while it is full,
/// and fails once every reader is gone.
#[partial]
#[never_panics]
#[unconfined]
pub fn pipe() -> Result<(PipeReader, PipeWriter)> {
    let mut both = [0; 8];
    checked(linux::pipe2(&mut both, O_CLOEXEC))?;

    let [a, b, c, d, e, f, g, h] = both;
    let reader = OwnedFd { descriptor: u32::from_le_bytes([a, b, c, d]) };
    let writer = OwnedFd { descriptor: u32::from_le_bytes([e, f, g, h]) };
    Ok((PipeReader(reader), PipeWriter(writer)))
}

pub struct PipeReader(OwnedFd);

pub struct PipeWriter(OwnedFd);

impl PipeReader {
    /// Another descriptor for the same end.
    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn try_clone(&self) -> Result<PipeReader> {
        Ok(PipeReader(self.0.try_clone()?))
    }
}

impl Drop for PipeReader {
    #[partial]
    #[never_panics]
    #[unconfined]
    fn drop(&mut self);
}

impl Read for PipeReader {
    ghost read_gives = { λ _ old _ result _. specs.streams.AtMost old result };

    ghost read_to_end_gives = { specs.streams.AppendsRest };

    ghost read_to_string_gives = { specs.streams.AsText specs.streams.AppendsRest };

    #[partial]
    #[never_panics]
    #[unconfined]
    fn read(&mut self, buffer: &mut [u8]) -> Result<usize> {
        io::described(io::read(self.0.descriptor, buffer))
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    fn read_to_end(&mut self, bytes: &mut Vec<u8>) -> Result<usize> {
        io::described(io::read_to_end(self.0.descriptor, bytes))
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    fn read_to_string(&mut self, text: &mut String) -> Result<usize> {
        let mut bytes = Vec::new();
        let answer = self.read_to_end(&mut bytes);
        io::append_text(text, bytes.as_slice(), answer)
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    fn read_vectored(&mut self, buffers: &mut [IoSliceMut<'_>]) -> Result<usize> {
        io::described(io::read_vectored(self.0.descriptor, buffers))
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    fn read_exact(&mut self, buffer: &mut [u8]) -> Result<()> {
        io::fill_by_reading(self, buffer)
    }
}

impl Read for &PipeReader {
    ghost read_gives = { λ _ old _ result _. specs.streams.AtMost old result };

    ghost read_to_end_gives = { specs.streams.AppendsRest };

    ghost read_to_string_gives = { specs.streams.AsText specs.streams.AppendsRest };

    #[partial]
    #[never_panics]
    #[unconfined]
    fn read(&mut self, buffer: &mut [u8]) -> Result<usize> {
        io::described(io::read(self.0.descriptor, buffer))
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    fn read_to_end(&mut self, bytes: &mut Vec<u8>) -> Result<usize> {
        io::described(io::read_to_end(self.0.descriptor, bytes))
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    fn read_to_string(&mut self, text: &mut String) -> Result<usize> {
        let mut bytes = Vec::new();
        let answer = self.read_to_end(&mut bytes);
        io::append_text(text, bytes.as_slice(), answer)
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    fn read_vectored(&mut self, buffers: &mut [IoSliceMut<'_>]) -> Result<usize> {
        io::described(io::read_vectored(self.0.descriptor, buffers))
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    fn read_exact(&mut self, buffer: &mut [u8]) -> Result<()> {
        io::fill_by_reading(self, buffer)
    }
}

impl PipeWriter {
    /// Another descriptor for the same end.
    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn try_clone(&self) -> Result<PipeWriter> {
        Ok(PipeWriter(self.0.try_clone()?))
    }
}

impl Drop for PipeWriter {
    #[partial]
    #[never_panics]
    #[unconfined]
    fn drop(&mut self);
}

impl Write for PipeWriter {
    ghost write_gives = { λ _ bytes result _. specs.streams.AtMost bytes result };

    #[partial]
    #[never_panics]
    #[unconfined]
    fn write(&mut self, bytes: &[u8]) -> Result<usize> {
        io::described(io::write(self.0.descriptor, bytes))
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    fn write_all(&mut self, bytes: &[u8]) -> Result<()> {
        io::write_all(self.0.descriptor, bytes)
    }

    fn flush(&mut self) -> Result<()> {
        Ok(())
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    fn write_vectored(&mut self, buffers: &[IoSlice<'_>]) -> Result<usize> {
        io::described(io::write_vectored(self.0.descriptor, buffers))
    }
}

impl Write for &PipeWriter {
    ghost write_gives = { λ _ bytes result _. specs.streams.AtMost bytes result };

    #[partial]
    #[never_panics]
    #[unconfined]
    fn write(&mut self, bytes: &[u8]) -> Result<usize> {
        io::described(io::write(self.0.descriptor, bytes))
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    fn write_all(&mut self, bytes: &[u8]) -> Result<()> {
        io::write_all(self.0.descriptor, bytes)
    }

    fn flush(&mut self) -> Result<()> {
        Ok(())
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    fn write_vectored(&mut self, buffers: &[IoSlice<'_>]) -> Result<usize> {
        io::described(io::write_vectored(self.0.descriptor, buffers))
    }
}

descriptor_impls!(PipeReader);
descriptor_impls!(PipeWriter);

impl Debug for PipeReader {
    #[partial]
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.debug_tuple("PipeReader").field(&FileDesc(&self.0)).finish()
    }
}

impl Debug for PipeWriter {
    #[partial]
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.debug_tuple("PipeWriter").field(&FileDesc(&self.0)).finish()
    }
}

#[derive(Clone, Copy)]
struct FileDesc<'a>(&'a OwnedFd);

impl Debug for FileDesc<'_> {
    #[partial]
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.debug_tuple("FileDesc").field(self.0).finish()
    }
}
