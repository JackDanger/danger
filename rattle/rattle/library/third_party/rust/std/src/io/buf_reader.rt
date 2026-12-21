// Modified by Anthropic, 2026-12-14

use core::marker::Model;
use crate::fmt::{self, Debug, Formatter};
use crate::io::adapters::{excess, widen};
use crate::io::buf_read::{append_line, append_until, skip_past};
use crate::io::read::{copy_start, fill_by_reading};
use crate::io::text::append_owned_text;
use crate::io::{BufRead, DEFAULT_CAPACITY, IoSliceMut, Read, Result, Seek, SeekFrom, lists};
use crate::string::String;
use crate::vec::Vec;

/// A reader that takes many bytes at a time from another.
pub struct BufReader<R> {
    inner: R,
    /// The unread bytes are those from `start` to `end`.
    storage: Vec<u8>,
    start: usize,
    end: usize,
    ghost in_order: { start ≤ end × end ≤ length storage },
}

impl<R> Model for BufReader<R> {
    ghost Value = { specs.buffers.Reader R };

    ghost BufReader = {
        λ inner storage start end. record {
          inner = inner;
          behind = take start storage;
          unread = drop start (take end storage);
          capacity = length storage;
        }
    };
}

unsafe impl<level m, #[may_dangle] R: Drop<m>> Drop<m> for BufReader<R> {
    ghost dropped = { λ it. R-Drop.dropped it.inner };

    #[inline]
    fn drop(&mut self);
}

impl<R: Read> BufReader<R> {
    pub fn new(inner: R) -> BufReader<R>
        ensures { result ≡ record { inner = inner; behind = []; unread = []; capacity = 8192 } }
        total_if { ⊤ }
        panics_only_if { ⊥ }
    {
        BufReader::with_capacity(DEFAULT_CAPACITY, inner)
    }

    pub fn with_capacity(capacity: usize, inner: R) -> BufReader<R>
        ensures { result ≡ record { inner = inner; behind = []; unread = []; capacity = capacity } }
        total_if { ⊤ }
        panics_only_if { ⊥ }
    {
        BufReader {
            inner,
            storage: Vec::zeroed(capacity),
            start: 0,
            end: 0,
        }
    }
}

impl<R> BufReader<R> {
    /// What has been taken and not yet read.
    #[inline]
    pub fn buffer(&self) -> &[u8]
        ensures { result.now ≡ self.now.unread }
    {
        self.storage
            .as_slice()
            .split_at(self.end)
            .0
            .split_at(self.start)
            .1
    }

    pub fn capacity(&self) -> usize
        ensures { result ≡ self.now.capacity }
    {
        self.storage.len()
    }

    pub fn get_ref(&self) -> &R
        ensures { result.now ≡ self.now.inner }
    {
        &self.inner
    }

    pub fn get_mut(&mut self) -> &mut R
        ensures before { result.old ≡ self.old.inner }
        ensures after { self.new ≡ record self.old { inner = result.new } }
    {
        &mut self.inner
    }

    /// This loses the buffered bytes.
    pub fn into_inner(self) -> R
        ensures { result ≡ self.inner }
    {
        let BufReader {
            inner,
            storage: _storage,
            start: _,
            end: _,
        } = self;
        inner
    }

    #[inline]
    fn unread(&self) -> usize
        ensures { result ≡ length self.now.unread }
    {
        self.end - self.start
    }

    #[inline]
    fn skip(&mut self, count: usize)
        ensures { self.new ≡ specs.buffers.consumed self.old count }
    {
        let left = excess(self.unread(), count);
        self.start = self.end - left;
    }

    #[inline]
    fn start(&self) -> usize
        ensures { result ≡ length self.now.behind }
    {
        self.start
    }

    /// `skip`, for a caller that read the start before it copied. So a loop needn't wait to read it again.
    #[inline]
    fn skip_from(&mut self, start: usize, count: usize)
        requires { (start ≡ length self.old.behind) × count ≤ length self.old.unread }
        ensures { self.new ≡ specs.buffers.consumed self.old count }
    {
        let place = &mut self.start;
        *place = start + count;
    }

    fn discard(&mut self)
        ensures { self.new ≡ specs.buffers.holding self.old self.old.inner [] }
    {
        self.start = 0;
        self.end = 0;
    }
}

impl<R: Seek> BufReader<R> {
    /// Unlike `seek`, this keeps the buffer if the new position is in it.
    pub fn seek_relative(&mut self, offset: i64) -> Result<()>
        ensures { specs.buffers.MovesBy R-Seek.seek_gives self.old offset result self.new }
    {
        let distance = offset.unsigned_abs();
        if offset < 0 && distance <= widen(self.start) {
            self.start -= distance as usize;
            return Ok(());
        }
        if offset >= 0 && distance <= widen(self.unread()) {
            self.skip(distance as usize);
            return Ok(());
        }
        self.go_to(SeekFrom::Current(offset))
    }

    fn go_to(&mut self, position: SeekFrom) -> Result<()>
        ensures {
            specs.seeking.GoesTo (specs.buffers.SeeksBuffered R-Seek.seek_gives) position self.old result self.new
        }
    {
        self.seek(position)?;
        Ok(())
    }

    fn seek_inside(&mut self, position: SeekFrom) -> Result<u64>
        ensures { specs.buffers.SeeksInside R-Seek.seek_gives position self.old result self.new }
    {
        let reached = self.inner.seek(position)?;
        self.discard();
        Ok(reached)
    }
}

impl<R: Read> BufReader<R> {
    /// A large read skips the buffer, which is empty.
    #[inline(never)]
    fn read_more(&mut self, buffer: &mut [u8]) -> Result<usize>
        requires { self.old.unread ≡ [] }
        ensures { specs.buffers.ReadsBuffered R-Read.read_gives self.old buffer.old buffer.new result self.new }
        total_if { specs.ending.Ends (R-Read.read-total_if this-call) }
        panics_only_if { specs.ending.ReadsPanic R-Read.read_gives (R-Read.read-allows this-call) }
    {
        if buffer.len() >= self.capacity() {
            self.discard();
            return self.inner.read(buffer);
        }
        let count = copy_start(self.fill_buf()?, buffer);
        self.consume(count);
        Ok(count)
    }
}

impl<R: Read> Read for BufReader<R> {
    ghost read_gives = { specs.buffers.ReadsBuffered R-Read.read_gives };

    ghost read_to_end_gives = { specs.buffers.EmptiesBuffered R-Read.read_to_end_gives };

    ghost read_to_string_gives = { specs.buffers.EmptiesBufferedText R-Read.read_to_end_gives };

    ghost read_exact_gives = { specs.streams.ReadsExact (specs.buffers.ReadsBuffered R-Read.read_gives) };

    #[inline]
    fn read(&mut self, buffer: &mut [u8]) -> Result<usize>
        total_if { specs.ending.Ends (R-Read.read-total_if this-call) }
        panics_only_if { specs.ending.ReadsPanic R-Read.read_gives (R-Read.read-allows this-call) }
    {
        if self.unread() == 0 {
            return self.read_more(buffer);
        }
        let start = self.start();
        let count = copy_start(self.buffer(), buffer);
        self.skip_from(start, count);
        Ok(count)
    }

    fn read_to_end(&mut self, bytes: &mut Vec<u8>) -> Result<usize>
        total_if { specs.ending.Ends (R-Read.read_to_end-total_if this-call) }
        panics_only_if {
            specs.ending.AppendsPanic R-Read.read_to_end_gives (R-Read.read_to_end-allows this-call)
        }
    {
        let buffered = self.unread();
        Vec::extend_from_bytes(bytes, self.buffer());
        self.discard();
        let more = self.get_mut().read_to_end(bytes)?;
        core::assert!(more <= bytes.len());
        Ok(buffered + more)
    }

    /// On an error, only an empty text keeps what was read so far.
    fn read_to_string(&mut self, text: &mut String) -> Result<usize>
        total_if { specs.ending.Ends (R-Read.read_to_end-total_if this-call) }
        panics_only_if {
            specs.ending.AppendsPanic R-Read.read_to_end_gives (R-Read.read_to_end-allows this-call)
        }
    {
        let mut bytes = Vec::new();
        let answer = self.read_to_end(&mut bytes);
        if answer.is_err() && !text.is_empty() {
            return answer;
        }
        append_owned_text(text, bytes, answer)
    }

    #[inline]
    #[partial]
    fn read_exact(&mut self, buffer: &mut [u8]) -> Result<()>
        panics_only_if { specs.ending.ReadsPanic R-Read.read_gives (R-Read.read-allows this-call) }
    {
        let (start, buffered, count) = (self.start(), self.buffer(), buffer.len());
        if buffered.len() < count {
            return fill_by_reading(self, buffer);
        }
        buffer.copy_from_slice(buffered.split_at(count).0);
        self.skip_from(start, count);
        Ok(())
    }

    fn read_vectored(&mut self, buffers: &mut [IoSliceMut<'_>]) -> Result<usize>
        total_if {
            specs.ending.Ends (R-Read.read-total_if this-call)
            × specs.ending.Ends (R-Read.read_vectored-total_if this-call)
        }
        panics_only_if {
            specs.ending.ReadsPanic R-Read.read_gives (R-Read.read-allows this-call)
            ⊎ specs.ending.Panics (R-Read.read_vectored-allows this-call)
        }
    {
        if self.unread() == 0 && lists::total_room(buffers) >= self.capacity() {
            self.discard();
            return self.get_mut().read_vectored(buffers);
        }
        let count = self.fill_buf()?.read_vectored(buffers)?;
        self.skip(count);
        Ok(count)
    }
}

impl<R: Read> BufRead for BufReader<R> {
    ghost fill_buf_gives = { specs.buffers.Refills R-Read.read_gives };

    ghost consume_gives = { specs.buffers.Consumes };

    ghost read_until_gives = {
        specs.streams.ReadsUntil (specs.buffers.Refills R-Read.read_gives)
          (specs.buffers.Consumes)
    };

    ghost skip_until_gives = {
        specs.streams.SkipsUntil (specs.buffers.Refills R-Read.read_gives)
          (specs.buffers.Consumes)
    };

    ghost read_line_gives = {
        specs.streams.AsText (
          specs.streams.ReadsUntil (specs.buffers.Refills R-Read.read_gives)
            (specs.buffers.Consumes) 10)
    };

    #[partial]
    fn read_until(&mut self, delimiter: u8, bytes: &mut Vec<u8>) -> Result<usize>
        panics_only_if { specs.ending.ReadsPanic R-Read.read_gives (R-Read.read-allows this-call) }
    {
        append_until(self, delimiter, bytes)
    }

    #[partial]
    fn skip_until(&mut self, delimiter: u8) -> Result<usize> {
        skip_past(self, delimiter)
    }

    #[partial]
    fn read_line(&mut self, text: &mut String) -> Result<usize>
        panics_only_if { specs.ending.ReadsPanic R-Read.read_gives (R-Read.read-allows this-call) }
    {
        append_line(self, text)
    }

    fn fill_buf(&mut self) -> Result<&[u8]>
        total_if { specs.ending.Ends (R-Read.read-total_if this-call) }
        panics_only_if { specs.ending.ReadsPanic R-Read.read_gives (R-Read.read-allows this-call) }
    {
        if self.unread() == 0 {
            self.start = 0;
            self.end = 0;
            let count = self.inner.read(self.storage.as_mut_slice())?;
            core::assert!(count <= self.storage.len());
            self.end = count;
        }
        Ok(self.buffer())
    }

    fn consume(&mut self, count: usize)
        total_if { ⊤ }
        panics_only_if { ⊥ }
    {
        self.skip(count);
    }
}

/// A position is that of the next unread byte, and not the inner reader's.
impl<R: Seek> Seek for BufReader<R> {
    ghost seek_gives = { specs.buffers.SeeksBuffered R-Seek.seek_gives };

    ghost rewind_gives = { specs.seeking.Rewinds (specs.buffers.SeeksBuffered R-Seek.seek_gives) };

    ghost stream_position_gives = { specs.buffers.TellsBuffered R-Seek.stream_position_gives };

    ghost seek_relative_gives = { specs.buffers.MovesBy R-Seek.seek_gives };

    fn seek(&mut self, position: SeekFrom) -> Result<u64> {
        let SeekFrom::Current(offset) = position else {
            return self.seek_inside(position)
        };
        let ahead = self.buffer().len() as i64;
        if offset >= i64::MIN + ahead {
            return self.seek_inside(SeekFrom::Current(offset - ahead));
        }
        self.seek_inside(SeekFrom::Current(0 - ahead))?;
        self.seek_inside(position)
    }

    fn rewind(&mut self) -> Result<()> {
        self.seek(SeekFrom::Start(0))?;
        Ok(())
    }

    /// It panics if the inner reader's position is less than the buffered count.
    fn stream_position(&mut self) -> Result<u64>
        total_if { (inner : _) → R-Seek.stream_position-total_if this-call inner }
        panics_only_if { ⊤ }
    {
        let (inside, unread) = (self.inner.stream_position()?, widen(self.unread()));
        core::assert!(unread <= inside);
        Ok(inside - unread)
    }

    fn seek_relative(&mut self, offset: i64) -> Result<()> {
        BufReader::seek_relative(self, offset)
    }
}

impl<R: Debug> Debug for BufReader<R> {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        let usage = Usage(self.unread(), self.capacity());
        f.debug_struct("BufReader")
            .field("reader", &self.inner)
            .field("buffer", &usage)
            .finish()
    }
}

/// How many bytes a buffer has, and its capacity.
#[derive(Clone, Copy)]
pub(super) struct Usage(pub(super) usize, pub(super) usize);

impl Debug for Usage {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        Debug::fmt(&self.0, f)?;
        f.write_str("/")?;
        Debug::fmt(&self.1, f)
    }
}
