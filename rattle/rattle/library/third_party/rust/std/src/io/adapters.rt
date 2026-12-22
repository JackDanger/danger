// Modified by Anthropic, 2026-12-14

//! What `Read`'s and `BufRead`'s methods wrap a reader in.

use core::marker::Model;
use crate::fmt::Debug;
use crate::io::buf_read::{append_line, append_until, skip_past};
use crate::io::read::{append_rest, append_rest_as_text, fill_by_reading};
use crate::io::{BufRead, IoSliceMut, Read, Result, lists};
use crate::string::String;
use crate::vec::Vec;

/// Each byte takes a call of `read`.
#[derive(Debug)]
pub struct Bytes<R> {
    pub(super) inner: R,
}

impl<R> Model for Bytes<R> {
    ghost Value = { R };

    ghost Bytes = { λ inner. inner };
}

unsafe impl<level m, #[may_dangle] R: Drop<m>> Drop<m> for Bytes<R> {
    ghost dropped = { R-Drop.dropped };

    #[inline]
    fn drop(&mut self);
}

impl<R: Read> Iterator for Bytes<R> {
    type Item = Result<u8>;

    ghost next_gives = { specs.iter.Lifted (specs.buffers.YieldsByte R-Read.read_gives) };

    #[inline]
    fn next(&mut self) -> Option<Result<u8>>
        total_if { specs.ending.ReadsEnd R-Read.read_gives (R-Read.read-total_if this-call) }
        panics_only_if { specs.ending.Panics (R-Read.read-allows this-call) }
    {
        let mut byte = [0];
        loop {
            match self.inner.read(&mut byte) {
                Ok(0) => return None,
                Ok(_) => return Some(Ok(byte[0])),
                Err(error) => {
                    if let Err(error) = error.unless_interrupted() {
                        return Some(Err(error));
                    }
                }
            }
        }
    }
}

/// The parts between the delimiters.
#[derive(Debug)]
pub struct Split<R> {
    pub(super) inner: R,
    pub(super) delimiter: u8,
}

impl<R> Model for Split<R> {
    ghost Value = { specs.buffers.Splitting R };

    ghost Split = { λ inner delimiter. record { inner = inner; delimiter = delimiter } };
}

unsafe impl<level m, #[may_dangle] R: Drop<m>> Drop<m> for Split<R> {
    ghost dropped = { λ it. R-Drop.dropped it.inner };

    #[inline]
    fn drop(&mut self);
}

impl<R: BufRead> Iterator for Split<R> {
    type Item = Result<Vec<u8>>;

    ghost next_gives = {
        specs.iter.Lifted λ before it after.
          specs.buffers.YieldsPart (R-BufRead.read_until_gives before.delimiter)
            (specs.buffers.without_end before.delimiter) before.inner it after.inner
          × (after.delimiter ≡ before.delimiter)
    };

    fn next(&mut self) -> Option<Result<Vec<u8>>>
        panics_only_if {
            (delimiter : ℕ)
            × specs.ending.Panics λ reader part. R-BufRead.read_until-allows this-call reader delimiter part
        }
    {
        let mut part = Vec::new();
        match self.inner.read_until(self.delimiter, &mut part) {
            Ok(0) => return None,
            Ok(_) => {}
            Err(error) => return Some(Err(error)),
        }
        if is_last(part.as_slice(), self.delimiter) {
            part.pop();
        }
        Some(Ok(part))
    }
}

/// The lines, without their `\n` or `\r\n`.
#[derive(Debug)]
pub struct Lines<R> {
    pub(super) inner: R,
}

impl<R> Model for Lines<R> {
    ghost Value = { R };

    ghost Lines = { λ inner. inner };
}

unsafe impl<level m, #[may_dangle] R: Drop<m>> Drop<m> for Lines<R> {
    ghost dropped = { R-Drop.dropped };

    #[inline]
    fn drop(&mut self);
}

impl<R: BufRead> Iterator for Lines<R> {
    type Item = Result<String>;

    ghost next_gives = {
        specs.iter.Lifted (specs.buffers.YieldsPart R-BufRead.read_line_gives specs.buffers.without_line_break)
    };

    fn next(&mut self) -> Option<Result<String>>
        panics_only_if { specs.ending.Panics (R-BufRead.read_line-allows this-call) }
    {
        let mut line = String::new();
        match self.inner.read_line(&mut line) {
            Ok(0) => return None,
            Ok(_) => {}
            Err(error) => return Some(Err(error)),
        }
        if is_last(line.as_bytes(), b'\n') {
            line.pop();
            if is_last(line.as_bytes(), b'\r') {
                line.pop();
            }
        }
        Some(Ok(line))
    }
}

fn is_last(bytes: &[u8], byte: u8) -> bool
    ensures { result ≡ specs.buffers.ends_in byte bytes.now }
{
    bytes.len() > 0 && bytes[bytes.len() - 1] == byte
}

/// One reader and then another.
#[derive(Debug)]
pub struct Chain<A, B> {
    pub(super) first: A,
    pub(super) second: B,
    pub(super) is_first_done: bool,
}

impl<A, B> Model for Chain<A, B> {
    ghost Value = { specs.buffers.Chained A B };

    ghost Chain = {
        λ first second is_first_done. record { first = first; second = second; is_first_done = is_first_done }
    };
}

unsafe impl<level m, #[may_dangle] A: Drop<m>, #[may_dangle] B: Drop<m>> Drop<m> for Chain<A, B> {
    ghost dropped = { λ it. A-Drop.dropped it.first × B-Drop.dropped it.second };

    #[inline]
    fn drop(&mut self);
}

impl<A, B> Chain<A, B> {
    pub fn get_ref(&self) -> (&A, &B)
        ensures { (result.0.now ≡ self.now.first) × (result.1.now ≡ self.now.second) }
    {
        (&self.first, &self.second)
    }

    pub fn get_mut(&mut self) -> (&mut A, &mut B)
        ensures before { (result.0.old ≡ self.old.first) × (result.1.old ≡ self.old.second) }
        ensures after { self.new ≡ record self.old { first = result.0.new; second = result.1.new } }
    {
        (&mut self.first, &mut self.second)
    }

    pub fn into_inner(self) -> (A, B)
        ensures { result ≡ (self.first, self.second) }
    {
        let Chain {
            first,
            second,
            is_first_done: _,
        } = self;
        (first, second)
    }
}

impl<A: Read, B: Read> Read for Chain<A, B> {
    ghost read_gives = { specs.buffers.ReadsChained A-Read.read_gives B-Read.read_gives };

    ghost read_to_end_gives = {
        specs.streams.ReadsToEnd (specs.buffers.ReadsChained A-Read.read_gives B-Read.read_gives)
    };

    ghost read_to_string_gives = {
        specs.streams.AsText (
          specs.streams.ReadsToEnd (specs.buffers.ReadsChained A-Read.read_gives B-Read.read_gives))
    };

    ghost read_exact_gives = {
        specs.streams.ReadsExact (specs.buffers.ReadsChained A-Read.read_gives B-Read.read_gives)
    };

    #[partial]
    fn read_to_end(&mut self, bytes: &mut Vec<u8>) -> Result<usize>
        panics_only_if {
            specs.ending.ReadsPanic A-Read.read_gives (A-Read.read-allows this-call)
            ⊎ specs.ending.ReadsPanic B-Read.read_gives (B-Read.read-allows this-call)
        }
    {
        append_rest(self, bytes)
    }

    #[partial]
    fn read_to_string(&mut self, text: &mut String) -> Result<usize>
        panics_only_if {
            specs.ending.ReadsPanic A-Read.read_gives (A-Read.read-allows this-call)
            ⊎ specs.ending.ReadsPanic B-Read.read_gives (B-Read.read-allows this-call)
        }
    {
        append_rest_as_text(self, text)
    }

    #[partial]
    fn read_exact(&mut self, buffer: &mut [u8]) -> Result<()>
        panics_only_if {
            specs.ending.ReadsPanic A-Read.read_gives (A-Read.read-allows this-call)
            ⊎ specs.ending.ReadsPanic B-Read.read_gives (B-Read.read-allows this-call)
        }
    {
        fill_by_reading(self, buffer)
    }

    fn read(&mut self, buffer: &mut [u8]) -> Result<usize>
        total_if {
            specs.ending.Ends (A-Read.read-total_if this-call)
            × specs.ending.Ends (B-Read.read-total_if this-call)
        }
        panics_only_if {
            specs.ending.Panics (A-Read.read-allows this-call)
            ⊎ specs.ending.Panics (B-Read.read-allows this-call)
        }
    {
        if !self.is_first_done {
            let count = self.first.read(buffer)?;
            if count > 0 || buffer.len() == 0 {
                return Ok(count);
            }
            self.is_first_done = true;
        }
        self.second.read(buffer)
    }

    fn read_vectored(&mut self, buffers: &mut [IoSliceMut<'_>]) -> Result<usize>
        total_if {
            specs.ending.Ends (A-Read.read_vectored-total_if this-call)
            × specs.ending.Ends (B-Read.read_vectored-total_if this-call)
        }
        panics_only_if {
            specs.ending.Panics (A-Read.read_vectored-allows this-call)
            ⊎ specs.ending.Panics (B-Read.read_vectored-allows this-call)
        }
    {
        if !self.is_first_done {
            let count = self.first.read_vectored(buffers)?;
            if count > 0 || lists::total_room(buffers) == 0 {
                return Ok(count);
            }
            self.is_first_done = true;
        }
        self.second.read_vectored(buffers)
    }
}

impl<A: BufRead, B: BufRead> BufRead for Chain<A, B> {
    ghost fill_buf_gives = { specs.buffers.ShowsChained A-BufRead.fill_buf_gives B-BufRead.fill_buf_gives };

    ghost consume_gives = { specs.buffers.ConsumesChained A-BufRead.consume_gives B-BufRead.consume_gives };

    ghost read_until_gives = {
        specs.streams.ReadsUntil (specs.buffers.ShowsChained A-BufRead.fill_buf_gives B-BufRead.fill_buf_gives)
          (specs.buffers.ConsumesChained A-BufRead.consume_gives B-BufRead.consume_gives)
    };

    ghost skip_until_gives = {
        specs.streams.SkipsUntil (specs.buffers.ShowsChained A-BufRead.fill_buf_gives B-BufRead.fill_buf_gives)
          (specs.buffers.ConsumesChained A-BufRead.consume_gives B-BufRead.consume_gives)
    };

    ghost read_line_gives = {
        specs.streams.AsText (
          specs.streams.ReadsUntil (specs.buffers.ShowsChained A-BufRead.fill_buf_gives B-BufRead.fill_buf_gives)
            (specs.buffers.ConsumesChained A-BufRead.consume_gives B-BufRead.consume_gives) 10)
    };

    #[partial]
    fn read_until(&mut self, delimiter: u8, bytes: &mut Vec<u8>) -> Result<usize>
        panics_only_if {
            specs.ending.FillsPanic A-BufRead.fill_buf_gives (A-BufRead.fill_buf-allows this-call)
              (A-BufRead.consume-allows this-call)
            ⊎ specs.ending.FillsPanic B-BufRead.fill_buf_gives (B-BufRead.fill_buf-allows this-call)
              (B-BufRead.consume-allows this-call)
        }
    {
        append_until(self, delimiter, bytes)
    }

    #[partial]
    fn skip_until(&mut self, delimiter: u8) -> Result<usize> {
        skip_past(self, delimiter)
    }

    #[partial]
    fn read_line(&mut self, text: &mut String) -> Result<usize>
        panics_only_if {
            specs.ending.FillsPanic A-BufRead.fill_buf_gives (A-BufRead.fill_buf-allows this-call)
              (A-BufRead.consume-allows this-call)
            ⊎ specs.ending.FillsPanic B-BufRead.fill_buf_gives (B-BufRead.fill_buf-allows this-call)
              (B-BufRead.consume-allows this-call)
        }
    {
        append_line(self, text)
    }

    fn fill_buf(&mut self) -> Result<&[u8]>
        total_if {
            ((stream : _) → A-BufRead.fill_buf-total_if this-call stream)
            × ((stream : _) → B-BufRead.fill_buf-total_if this-call stream)
        }
        panics_only_if {
            ((stream : _) × A-BufRead.fill_buf-allows this-call stream panic)
            ⊎ ((stream : _) × B-BufRead.fill_buf-allows this-call stream panic)
        }
    {
        let Chain {
            first,
            second,
            is_first_done,
        } = self;
        if !*is_first_done {
            let buffered = first.fill_buf()?;
            if buffered.len() > 0 {
                return Ok(buffered);
            }
            *is_first_done = true;
        }
        second.fill_buf()
    }

    fn consume(&mut self, count: usize)
        total_if {
            specs.ending.Ends (A-BufRead.consume-total_if this-call)
            × specs.ending.Ends (B-BufRead.consume-total_if this-call)
        }
        panics_only_if {
            ((self.old.is_first_done ≡ false) × (last : A)
              × A-BufRead.consume-allows this-call (record { old = self.old.first; new = last }) count panic)
            ⊎ ((self.old.is_first_done ≡ true) × (last : B)
              × B-BufRead.consume-allows this-call (record { old = self.old.second; new = last }) count panic)
        }
    {
        if self.is_first_done {
            self.second.consume(count)
        } else {
            self.first.consume(count)
        }
    }
}

/// A reader that ends after a number of bytes.
#[derive(Debug)]
pub struct Take<R> {
    pub(super) inner: R,
    pub(super) limit: u64,
}

impl<R> Model for Take<R> {
    ghost Value = { specs.buffers.Limited R };

    ghost Take = { λ inner limit. record { inner = inner; limit = limit } };
}

unsafe impl<level m, #[may_dangle] R: Drop<m>> Drop<m> for Take<R> {
    ghost dropped = { λ it. R-Drop.dropped it.inner };

    #[inline]
    fn drop(&mut self);
}

impl<R> Take<R> {
    /// How many bytes are still allowed.
    pub fn limit(&self) -> u64
        ensures { result ≡ self.now.limit }
    {
        self.limit
    }

    pub fn set_limit(&mut self, limit: u64)
        ensures { self.new ≡ record self.old { limit = limit } }
    {
        self.limit = limit;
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

    pub fn into_inner(self) -> R
        ensures { result ≡ self.inner }
    {
        let Take { inner, limit: _ } = self;
        inner
    }
}

impl<R: Read> Read for Take<R> {
    ghost read_gives = { specs.buffers.ReadsLimited R-Read.read_gives };

    ghost read_to_end_gives = { specs.streams.ReadsToEnd (specs.buffers.ReadsLimited R-Read.read_gives) };

    ghost read_to_string_gives = {
        specs.streams.AsText (specs.streams.ReadsToEnd (specs.buffers.ReadsLimited R-Read.read_gives))
    };

    ghost read_exact_gives = { specs.streams.ReadsExact (specs.buffers.ReadsLimited R-Read.read_gives) };

    #[partial]
    fn read_to_end(&mut self, bytes: &mut Vec<u8>) -> Result<usize>
        panics_only_if { specs.ending.ReadsPanic R-Read.read_gives (R-Read.read-allows this-call) }
    {
        append_rest(self, bytes)
    }

    #[partial]
    fn read_to_string(&mut self, text: &mut String) -> Result<usize>
        panics_only_if { specs.ending.ReadsPanic R-Read.read_gives (R-Read.read-allows this-call) }
    {
        append_rest_as_text(self, text)
    }

    #[partial]
    fn read_exact(&mut self, buffer: &mut [u8]) -> Result<()>
        panics_only_if { specs.ending.ReadsPanic R-Read.read_gives (R-Read.read-allows this-call) }
    {
        fill_by_reading(self, buffer)
    }

    fn read(&mut self, buffer: &mut [u8]) -> Result<usize>
        total_if { specs.ending.Ends (R-Read.read-total_if this-call) }
        panics_only_if { specs.ending.ReadsPanic R-Read.read_gives (R-Read.read-allows this-call) }
    {
        if self.limit == 0 {
            return Ok(0);
        }
        let allowed = at_most(buffer.len(), self.limit);
        let count = self.inner.read(buffer.split_at_mut(allowed).0)?;
        core::assert!(widen(count) <= self.limit);
        self.limit -= widen(count);
        Ok(count)
    }
}

impl<R: BufRead> BufRead for Take<R> {
    ghost fill_buf_gives = { specs.buffers.ShowsLimited R-BufRead.fill_buf_gives };

    ghost consume_gives = { specs.buffers.ConsumesLimited R-BufRead.consume_gives };

    ghost read_until_gives = {
        specs.streams.ReadsUntil (specs.buffers.ShowsLimited R-BufRead.fill_buf_gives)
          (specs.buffers.ConsumesLimited R-BufRead.consume_gives)
    };

    ghost skip_until_gives = {
        specs.streams.SkipsUntil (specs.buffers.ShowsLimited R-BufRead.fill_buf_gives)
          (specs.buffers.ConsumesLimited R-BufRead.consume_gives)
    };

    ghost read_line_gives = {
        specs.streams.AsText (
          specs.streams.ReadsUntil (specs.buffers.ShowsLimited R-BufRead.fill_buf_gives)
            (specs.buffers.ConsumesLimited R-BufRead.consume_gives) 10)
    };

    #[partial]
    fn read_until(&mut self, delimiter: u8, bytes: &mut Vec<u8>) -> Result<usize>
        panics_only_if {
            specs.ending.FillsPanic R-BufRead.fill_buf_gives (R-BufRead.fill_buf-allows this-call)
              (R-BufRead.consume-allows this-call)
        }
    {
        append_until(self, delimiter, bytes)
    }

    #[partial]
    fn skip_until(&mut self, delimiter: u8) -> Result<usize> {
        skip_past(self, delimiter)
    }

    #[partial]
    fn read_line(&mut self, text: &mut String) -> Result<usize>
        panics_only_if {
            specs.ending.FillsPanic R-BufRead.fill_buf_gives (R-BufRead.fill_buf-allows this-call)
              (R-BufRead.consume-allows this-call)
        }
    {
        append_line(self, text)
    }

    fn fill_buf(&mut self) -> Result<&[u8]>
        total_if { (stream : _) → R-BufRead.fill_buf-total_if this-call stream }
        panics_only_if { (stream : _) × R-BufRead.fill_buf-allows this-call stream panic }
    {
        let limit = self.limit;
        if limit == 0 {
            return Ok("".as_bytes());
        }
        let buffered = self.inner.fill_buf()?;
        Ok(buffered.split_at(at_most(buffered.len(), limit)).0)
    }

    fn consume(&mut self, count: usize)
        total_if { specs.ending.Ends (R-BufRead.consume-total_if this-call) }
        panics_only_if {
            (last : R)
            × R-BufRead.consume-allows this-call (record { old = self.old.inner; new = last })
                (min count self.old.limit) panic
        }
    {
        let count = at_most(count, self.limit);
        self.limit -= widen(count);
        self.inner.consume(count);
    }
}

#[inline]
pub(super) fn widen(count: usize) -> u64
    ensures { result ≡ count }
{
    count as u64
}

#[inline]
pub(super) fn excess(count: usize, over: usize) -> usize
    ensures { result ≡ count - over }
{
    if count < over { 0 } else { count - over }
}

#[inline]
pub(super) fn wide_sum(total: u64, more: usize) -> u64
    ensures { result ≡ min (total + more) (2 ^ 64 - 1) }
{
    let more = widen(more);
    if total > u64::MAX - more {
        u64::MAX
    } else {
        total + more
    }
}

#[inline]
pub(super) fn at_most(count: usize, limit: u64) -> usize
    ensures is { result ≡ min count limit }
    ensures fits { count < 2 ^ 64 }
{
    if limit < widen(count) {
        limit as usize
    } else {
        count
    }
}
