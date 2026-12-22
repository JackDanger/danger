// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! IO through a pointer to a `dyn`.

use crate::io::{BufRead, DynBufRead, DynRead, DynSeek, DynWrite, IoSlice, IoSliceMut, Read, Result, Seek, SeekFrom, Write};
use crate::string::String;
use crate::vec::Vec;
use super::{BoxDyn, MutDyn};

impl<D: DynRead> Read for MutDyn<'_, D> {
    #[partial]
    #[unconfined]
    fn read(&mut self, buffer: &mut [u8]) -> Result<usize> {
        D::read(*self, buffer)
    }

    #[partial]
    #[unconfined]
    fn read_to_end(&mut self, bytes: &mut Vec<u8>) -> Result<usize> {
        D::read_to_end(*self, bytes)
    }

    #[partial]
    #[unconfined]
    fn read_to_string(&mut self, text: &mut String) -> Result<usize> {
        D::read_to_string(*self, text)
    }

    #[partial]
    #[unconfined]
    fn read_exact(&mut self, buffer: &mut [u8]) -> Result<()> {
        D::read_exact(*self, buffer)
    }

    #[partial]
    #[unconfined]
    fn read_vectored(&mut self, buffers: &mut [IoSliceMut<'_>]) -> Result<usize> {
        D::read_vectored(*self, buffers)
    }
}

impl<D: DynRead> Read for BoxDyn<D> {
    #[partial]
    #[unconfined]
    fn read(&mut self, buffer: &mut [u8]) -> Result<usize> {
        D::read(self.as_mut(), buffer)
    }

    #[partial]
    #[unconfined]
    fn read_to_end(&mut self, bytes: &mut Vec<u8>) -> Result<usize> {
        D::read_to_end(self.as_mut(), bytes)
    }

    #[partial]
    #[unconfined]
    fn read_to_string(&mut self, text: &mut String) -> Result<usize> {
        D::read_to_string(self.as_mut(), text)
    }

    #[partial]
    #[unconfined]
    fn read_exact(&mut self, buffer: &mut [u8]) -> Result<()> {
        D::read_exact(self.as_mut(), buffer)
    }

    #[partial]
    #[unconfined]
    fn read_vectored(&mut self, buffers: &mut [IoSliceMut<'_>]) -> Result<usize> {
        D::read_vectored(self.as_mut(), buffers)
    }
}

impl<D: DynRead + DynBufRead> BufRead for MutDyn<'_, D> {
    #[partial]
    #[unconfined]
    fn fill_buf(&mut self) -> Result<&[u8]> {
        D::fill_buf(*self)
    }

    #[partial]
    fn consume(&mut self, count: usize) {
        D::consume(*self, count)
    }

    #[partial]
    #[unconfined]
    fn read_until(&mut self, delimiter: u8, bytes: &mut Vec<u8>) -> Result<usize> {
        D::read_until(*self, delimiter, bytes)
    }

    #[partial]
    #[unconfined]
    fn skip_until(&mut self, delimiter: u8) -> Result<usize> {
        D::skip_until(*self, delimiter)
    }

    #[partial]
    #[unconfined]
    fn read_line(&mut self, text: &mut String) -> Result<usize> {
        D::read_line(*self, text)
    }
}

impl<D: DynRead + DynBufRead> BufRead for BoxDyn<D> {
    #[partial]
    #[unconfined]
    fn fill_buf(&mut self) -> Result<&[u8]> {
        D::fill_buf(self.as_mut())
    }

    #[partial]
    fn consume(&mut self, count: usize) {
        D::consume(self.as_mut(), count)
    }

    #[partial]
    #[unconfined]
    fn read_until(&mut self, delimiter: u8, bytes: &mut Vec<u8>) -> Result<usize> {
        D::read_until(self.as_mut(), delimiter, bytes)
    }

    #[partial]
    #[unconfined]
    fn skip_until(&mut self, delimiter: u8) -> Result<usize> {
        D::skip_until(self.as_mut(), delimiter)
    }

    #[partial]
    #[unconfined]
    fn read_line(&mut self, text: &mut String) -> Result<usize> {
        D::read_line(self.as_mut(), text)
    }
}

impl<D: DynSeek> Seek for MutDyn<'_, D> {
    #[partial]
    #[unconfined]
    fn seek(&mut self, position: SeekFrom) -> Result<u64> {
        D::seek(*self, position)
    }

    #[partial]
    #[unconfined]
    fn rewind(&mut self) -> Result<()> {
        D::rewind(*self)
    }

    #[partial]
    #[unconfined]
    fn stream_position(&mut self) -> Result<u64> {
        D::stream_position(*self)
    }

    #[partial]
    #[unconfined]
    fn seek_relative(&mut self, offset: i64) -> Result<()> {
        D::seek_relative(*self, offset)
    }
}

impl<D: DynSeek> Seek for BoxDyn<D> {
    #[partial]
    #[unconfined]
    fn seek(&mut self, position: SeekFrom) -> Result<u64> {
        D::seek(self.as_mut(), position)
    }

    #[partial]
    #[unconfined]
    fn rewind(&mut self) -> Result<()> {
        D::rewind(self.as_mut())
    }

    #[partial]
    #[unconfined]
    fn stream_position(&mut self) -> Result<u64> {
        D::stream_position(self.as_mut())
    }

    #[partial]
    #[unconfined]
    fn seek_relative(&mut self, offset: i64) -> Result<()> {
        D::seek_relative(self.as_mut(), offset)
    }
}

impl<D: DynWrite> Write for MutDyn<'_, D> {
    #[partial]
    #[unconfined]
    fn write(&mut self, bytes: &[u8]) -> Result<usize> {
        D::write(*self, bytes)
    }

    #[partial]
    #[unconfined]
    fn flush(&mut self) -> Result<()> {
        D::flush(*self)
    }

    #[partial]
    #[unconfined]
    fn write_all(&mut self, bytes: &[u8]) -> Result<()> {
        D::write_all(*self, bytes)
    }

    #[partial]
    #[unconfined]
    fn write_vectored(&mut self, buffers: &[IoSlice<'_>]) -> Result<usize> {
        D::write_vectored(*self, buffers)
    }
}

impl<D: DynWrite> Write for BoxDyn<D> {
    #[partial]
    #[unconfined]
    fn write(&mut self, bytes: &[u8]) -> Result<usize> {
        D::write(self.as_mut(), bytes)
    }

    #[partial]
    #[unconfined]
    fn flush(&mut self) -> Result<()> {
        D::flush(self.as_mut())
    }

    #[partial]
    #[unconfined]
    fn write_all(&mut self, bytes: &[u8]) -> Result<()> {
        D::write_all(self.as_mut(), bytes)
    }

    #[partial]
    #[unconfined]
    fn write_vectored(&mut self, buffers: &[IoSlice<'_>]) -> Result<usize> {
        D::write_vectored(self.as_mut(), buffers)
    }
}
