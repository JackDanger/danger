// Modified by Anthropic, 2026-12-14

//! Copying a stream, and the streams that hold nothing.

use core::marker::Model;
use core::slice::fill_bytes;
use crate::fmt::Debug;
use crate::io::{BufRead, DEFAULT_CAPACITY, IoSlice, IoSliceMut, Read, Result, Seek, SeekFrom, Write, lists};
use crate::io::adapters::wide_sum;
use crate::io::read::ended_early;
use crate::string::String;
use crate::vec::Vec;

/// A short stream needs no large buffer, which takes longer to clear than to use.
const SMALL_CAPACITY: usize = 512;

/// Writes all that the reader has left, and returns how many bytes that was, up to `u64::MAX`.
#[partial]
pub fn copy<R: Read, W: Write>(reader: &mut R, writer: &mut W) -> Result<u64>
    ensures {
        specs.streams.CopiesAll R-Read.read_gives W-Write.write_all_gives
          (reader.old, writer.old) result (reader.new, writer.new)
    }
    panics_only_if {
        specs.ending.ReadsPanic R-Read.read_gives (R-Read.read-allows this-call)
        ⊎ specs.ending.Panics (W-Write.write_all-allows this-call)
    }
{
    let mut total: u64 = 0;
    let mut small = [0; SMALL_CAPACITY];
    loop {
        let Some(count) = relay(reader, writer, &mut small)? else {
            return Ok(total)
        };
        total = wide_sum(total, count);
        if count == SMALL_CAPACITY {
            break;
        }
    }

    let mut large = [0; DEFAULT_CAPACITY];
    while let Some(count) = relay(reader, writer, &mut large)? {
        total = wide_sum(total, count);
    }
    Ok(total)
}

/// One read, and the write of what it gave. `None` is the reader's end.
#[inline(always)]
fn relay<R: Read, W: Write>(reader: &mut R, writer: &mut W, buffer: &mut [u8]) -> Result<Option<usize>>
    requires { 0 < length buffer.old }
    ensures {
        specs.copying.RelaysOnce R-Read.read_gives W-Write.write_all_gives
          (reader.old, writer.old) result (reader.new, writer.new)
    }
    total_if {
        specs.ending.Ends (R-Read.read-total_if this-call) × specs.ending.Ends (W-Write.write_all-total_if this-call)
    }
    panics_only_if {
        specs.ending.ReadsPanic R-Read.read_gives (R-Read.read-allows this-call)
        ⊎ specs.ending.Panics (W-Write.write_all-allows this-call)
    }
{
    match reader.read(buffer) {
        Ok(0) => Ok(None),
        Ok(count) => {
            writer.write_all(buffer.get(..count).unwrap())?;
            Ok(Some(count))
        }
        Err(error) => {
            error.unless_interrupted()?;
            Ok(Some(0))
        }
    }
}

pub fn read_to_string<R: Read + Drop>(mut reader: R) -> Result<String>
    ensures {
        (text : List ℕ) × (answer : specs.streams.Answer ℕ) × (after : R)
        × R-Read.read_to_string_gives reader [] text answer after
        × (result ≡ elim answer as (λ _. specs.streams.Answer (List ℕ)) [ Ok _ ↦ Ok text | Err error ↦ Err error ])
    }
{
    let mut text = String::new();
    reader.read_to_string(&mut text)?;
    Ok(text)
}

/// A stream that is always at its end, and ignores what is written.
#[derive(Clone, Copy, Debug, Default)]
pub struct Empty;

pub const fn empty() -> Empty {
    Empty
}

impl Read for Empty {
    ghost read_gives = { λ _ old new result _. (result ≡ Ok 0) × (new ≡ old) };

    ghost read_to_end_gives = { λ _ old new result _. (result ≡ Ok 0) × (new ≡ old) };

    ghost read_to_string_gives = { λ _ old new result _. (result ≡ Ok 0) × (new ≡ old) };

    ghost read_exact_gives = { λ _ old new result _. specs.memory.Fills [] old new result [] };

    fn read(&mut self, _buffer: &mut [u8]) -> Result<usize> {
        Ok(0)
    }

    fn read_to_end(&mut self, _bytes: &mut Vec<u8>) -> Result<usize> {
        Ok(0)
    }

    fn read_to_string(&mut self, _text: &mut String) -> Result<usize> {
        Ok(0)
    }

    fn read_exact(&mut self, buffer: &mut [u8]) -> Result<()> {
        if buffer.len() > 0 {
            Err(ended_early())
        } else {
            Ok(())
        }
    }
}

impl BufRead for Empty {
    ghost fill_buf_gives = { λ _ result _. result ≡ Ok (record { now = [] }) };

    ghost read_until_gives = { λ _ _ old new result _. (result ≡ Ok 0) × (new ≡ old) };

    ghost skip_until_gives = { λ _ _ result _. result ≡ Ok 0 };

    ghost read_line_gives = { λ _ old new result _. (result ≡ Ok 0) × (new ≡ old) };

    fn fill_buf(&mut self) -> Result<&[u8]> {
        Ok("".as_bytes())
    }

    fn consume(&mut self, _count: usize) {}

    fn read_until(&mut self, _delimiter: u8, _bytes: &mut Vec<u8>) -> Result<usize> {
        Ok(0)
    }

    fn skip_until(&mut self, _delimiter: u8) -> Result<usize> {
        Ok(0)
    }

    fn read_line(&mut self, _text: &mut String) -> Result<usize> {
        Ok(0)
    }
}

impl Seek for Empty {
    ghost seek_gives = { λ _ _ result _. result ≡ Ok 0 };

    fn seek(&mut self, _position: SeekFrom) -> Result<u64> {
        Ok(0)
    }
}

impl Write for Empty {
    ghost write_gives = { λ _ bytes result _. result ≡ Ok (length bytes) };

    ghost flush_gives = { λ _ result _. result ≡ Ok tt };

    ghost write_all_gives = { λ _ _ result _. result ≡ Ok tt };

    fn write(&mut self, bytes: &[u8]) -> Result<usize> {
        Ok(bytes.len())
    }

    fn flush(&mut self) -> Result<()> {
        Ok(())
    }

    fn write_all(&mut self, _bytes: &[u8]) -> Result<()> {
        Ok(())
    }

    fn write_vectored(&mut self, buffers: &[IoSlice<'_>]) -> Result<usize> {
        Ok(lists::total_size(buffers))
    }
}

/// A writer that ignores its bytes.
#[derive(Clone, Copy, Debug, Default)]
pub struct Sink;

pub const fn sink() -> Sink {
    Sink
}

impl Write for Sink {
    ghost write_gives = { λ _ bytes result _. result ≡ Ok (length bytes) };

    ghost flush_gives = { λ _ result _. result ≡ Ok tt };

    ghost write_all_gives = { λ _ _ result _. result ≡ Ok tt };

    fn write(&mut self, bytes: &[u8]) -> Result<usize> {
        Ok(bytes.len())
    }

    fn flush(&mut self) -> Result<()> {
        Ok(())
    }

    fn write_all(&mut self, _bytes: &[u8]) -> Result<()> {
        Ok(())
    }

    fn write_vectored(&mut self, buffers: &[IoSlice<'_>]) -> Result<usize> {
        Ok(lists::total_size(buffers))
    }
}

/// A reader that gives one byte forever.
#[derive(Debug, Drop)]
pub struct Repeat {
    byte: u8,
}

impl Model for Repeat {
    ghost Value = { ℕ };

    ghost Repeat = { λ byte. byte };
}

pub const fn repeat(byte: u8) -> Repeat
    ensures { result ≡ byte }
{
    Repeat { byte }
}

impl Read for Repeat {
    ghost read_gives = {
        λ byte old new result after.
          (result ≡ Ok (length old)) × (new ≡ specs.vec.replicate (length old) byte) × (after ≡ byte)
    };

    ghost read_exact_gives = {
        λ byte old new result after.
          (result ≡ Ok tt) × (new ≡ specs.vec.replicate (length old) byte) × (after ≡ byte)
    };

    fn read(&mut self, buffer: &mut [u8]) -> Result<usize> {
        fill_bytes(buffer, self.byte);
        Ok(buffer.len())
    }

    fn read_exact(&mut self, buffer: &mut [u8]) -> Result<()> {
        fill_bytes(buffer, self.byte);
        Ok(())
    }

    fn read_vectored(&mut self, buffers: &mut [IoSliceMut<'_>]) -> Result<usize> {
        lists::read_each!(self, buffers)
    }
}
