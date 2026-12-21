// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `&File` or an `Arc<File>` is a stream too, since Linux keeps the position.

use crate::fs::File;
use crate::fs::system::read_rest;
use crate::io::{self, IoSlice, IoSliceMut, Read, Seek, SeekFrom, Write};
use crate::sync::Arc;
use crate::string::String;
use crate::vec::Vec;

impl Read for &File {
    ghost read_gives = { λ _ old _ result _. specs.streams.AtMost old result };

    ghost read_to_end_gives = { specs.streams.AppendsRest };

    ghost read_to_string_gives = { specs.streams.AsText specs.streams.AppendsRest };

    #[partial]
    #[never_panics]
    #[unconfined]
    fn read(&mut self, buffer: &mut [u8]) -> io::Result<usize> {
        io::described(io::read(self.descriptor(), buffer))
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    fn read_to_end(&mut self, bytes: &mut Vec<u8>) -> io::Result<usize> {
        read_rest(self.descriptor(), bytes)
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    fn read_to_string(&mut self, text: &mut String) -> io::Result<usize> {
        let mut bytes = Vec::new();
        let answer = self.read_to_end(&mut bytes);
        io::append_text(text, bytes.as_slice(), answer)
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    fn read_exact(&mut self, buffer: &mut [u8]) -> io::Result<()> {
        io::fill_by_reading(self, buffer)
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    fn read_vectored(&mut self, buffers: &mut [IoSliceMut<'_>]) -> io::Result<usize> {
        io::described(io::read_vectored(self.descriptor(), buffers))
    }
}

impl Write for &File {
    ghost write_gives = { λ _ bytes result _. specs.streams.AtMost bytes result };

    #[partial]
    #[never_panics]
    #[unconfined]
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        io::described(io::write(self.descriptor(), bytes))
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    fn write_all(&mut self, bytes: &[u8]) -> io::Result<()> {
        io::write_all(self.descriptor(), bytes)
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    fn write_vectored(&mut self, buffers: &[IoSlice<'_>]) -> io::Result<usize> {
        io::described(io::write_vectored(self.descriptor(), buffers))
    }
}

impl Seek for &File {
    #[partial]
    #[never_panics]
    #[unconfined]
    fn seek(&mut self, position: SeekFrom) -> io::Result<u64> {
        io::seek_descriptor(self.descriptor(), position)
    }
}

impl Read for Arc<File> {
    ghost read_gives = { λ _ old _ result _. specs.streams.AtMost old result };

    ghost read_to_end_gives = { specs.streams.AppendsRest };

    ghost read_to_string_gives = { specs.streams.AsText specs.streams.AppendsRest };

    #[partial]
    #[never_panics]
    #[unconfined]
    fn read(&mut self, buffer: &mut [u8]) -> io::Result<usize> {
        io::described(io::read(self.descriptor(), buffer))
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    fn read_to_end(&mut self, bytes: &mut Vec<u8>) -> io::Result<usize> {
        read_rest(self.descriptor(), bytes)
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    fn read_to_string(&mut self, text: &mut String) -> io::Result<usize> {
        let mut bytes = Vec::new();
        let answer = self.read_to_end(&mut bytes);
        io::append_text(text, bytes.as_slice(), answer)
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    fn read_vectored(&mut self, buffers: &mut [IoSliceMut<'_>]) -> io::Result<usize> {
        io::described(io::read_vectored(self.descriptor(), buffers))
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    fn read_exact(&mut self, buffer: &mut [u8]) -> io::Result<()> {
        io::fill_by_reading(self, buffer)
    }
}

impl Write for Arc<File> {
    ghost write_gives = { λ _ bytes result _. specs.streams.AtMost bytes result };

    #[partial]
    #[never_panics]
    #[unconfined]
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        io::described(io::write(self.descriptor(), bytes))
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    fn write_all(&mut self, bytes: &[u8]) -> io::Result<()> {
        io::write_all(self.descriptor(), bytes)
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    fn write_vectored(&mut self, buffers: &[IoSlice<'_>]) -> io::Result<usize> {
        io::described(io::write_vectored(self.descriptor(), buffers))
    }
}

impl Seek for Arc<File> {
    #[partial]
    #[never_panics]
    #[unconfined]
    fn seek(&mut self, position: SeekFrom) -> io::Result<u64> {
        io::seek_descriptor(self.descriptor(), position)
    }
}
