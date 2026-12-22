// Modified by Anthropic, 2026-12-14

use core::str;
use crate::boxed::Box;
use crate::collections::VecDeque;
use crate::io::text::{append_owned_text, not_text};
use crate::io::{
    BufRead, Bytes, Chain, DEFAULT_CAPACITY, Error, IoSliceMut, Result, Take, lists, message,
};
use crate::object::MutDyn;
use crate::string::String;
use crate::vec::Vec;

/// Each member relates the reader before a call, the bytes that it is lent before and after, the result and
/// the reader after.
#[default_in_dyn]
pub trait Read {
    ghost read_gives: { specs.streams.Reading Self ℕ } = { λ _ _ _ _ _. ⊤ };

    ghost read_to_end_gives: { specs.streams.Reading Self ℕ } = { λ _ _ _ _ _. ⊤ };

    ghost read_to_string_gives: { specs.streams.Reading Self ℕ } = { λ _ _ _ _ _. ⊤ };

    ghost read_exact_gives: { specs.streams.Reading Self ⊤ } = { λ _ _ _ _ _. ⊤ };

    /// Fills the start of the buffer, and returns how many bytes that was. It is 0 at the end.
    fn read(&mut self, buffer: &mut [u8]) -> Result<usize>
        ensures { read_gives self.old buffer.old buffer.new result self.new };

    /// `read`, into the buffers in order. By default it uses only the first that isn't empty.
    fn read_vectored(&mut self, buffers: &mut [IoSliceMut<'_>]) -> Result<usize> {
        self.read(lists::first_with_room(buffers))
    }

    /// Appends all that is left. On an error, what was read so far stays.
    #[partial]
    fn read_to_end(&mut self, bytes: &mut Vec<u8>) -> Result<usize>
        ensures { read_to_end_gives self.old bytes.old bytes.new result self.new }
    {
        append_rest(self, bytes)
    }

    /// Appends nothing if what is left isn't UTF-8.
    fn read_to_string(&mut self, text: &mut String) -> Result<usize>
        ensures { read_to_string_gives self.old text.old text.new result self.new }
    {
        let mut bytes = Vec::new();
        let answer = self.read_to_end(&mut bytes);
        append_owned_text(text, bytes, answer)
    }

    #[partial]
    fn read_exact(&mut self, buffer: &mut [u8]) -> Result<()>
        ensures { read_exact_gives self.old buffer.old buffer.new result self.new }
    {
        fill_by_reading(self, buffer)
    }

    final fn by_ref(&mut self) -> &mut Self
        ensures { result ≡ self }
    {
        self
    }

    final fn bytes(self) -> Bytes<Self>
        ensures { result ≡ self }
    {
        Bytes { inner: self }
    }

    final fn chain<R: Read>(self, second: R) -> Chain<Self, R>
        ensures { result ≡ record { first = self; second = second; is_first_done = false } }
    {
        Chain {
            first: self,
            second,
            is_first_done: false,
        }
    }

    final fn take(self, limit: u64) -> Take<Self>
        ensures { result ≡ record { inner = self; limit = limit } }
    {
        Take { inner: self, limit }
    }
}

#[partial]
pub(crate) fn append_rest<R: Read>(reader: &mut R, bytes: &mut Vec<u8>) -> Result<usize>
    ensures { specs.streams.ReadsToEnd R-Read.read_gives reader.old bytes.old bytes.new result reader.new }
    panics_only_if { specs.ending.ReadsPanic R-Read.read_gives (R-Read.read-allows this-call) }
{
    let start = bytes.len();
    let mut chunk = [0; DEFAULT_CAPACITY];
    loop {
        match reader.read(&mut chunk) {
            Ok(0) => return Ok(bytes.len() - start),
            Ok(count) => Vec::extend_from_bytes(bytes, chunk.get(..count).unwrap()),
            Err(error) => error.unless_interrupted()?,
        }
    }
}

#[partial]
pub(crate) fn append_rest_as_text<R: Read>(reader: &mut R, text: &mut String) -> Result<usize>
    ensures { specs.streams.AsText R-Read.read_to_end_gives reader.old text.old text.new result reader.new }
    panics_only_if { specs.ending.Panics (R-Read.read_to_end-allows this-call) }
{
    let mut bytes = Vec::new();
    let answer = reader.read_to_end(&mut bytes);
    append_owned_text(text, bytes, answer)
}

/// Panics if `read` claims more bytes than there is room for.
pub(crate) fn fill_by_reading<R: Read>(reader: &mut R, buffer: &mut [u8]) -> Result<()>
    ensures { specs.streams.ReadsExact R-Read.read_gives reader.old buffer.old buffer.new result reader.new }
    total_if { specs.ending.ReadsEnd R-Read.read_gives (R-Read.read-total_if this-call) }
    panics_only_if { specs.ending.ReadsPanic R-Read.read_gives (R-Read.read-allows this-call) }
{
    let mut rest = buffer;
    while rest.len() > 0 {
        match reader.read(rest) {
            Ok(0) => return Err(ended_early()),
            Ok(count) if count <= rest.len() => rest = rest.split_at_mut(count).1,
            Ok(_) => abort(),
            Err(error) => error.unless_interrupted()?,
        }
    }
    Ok(())
}

pub(super) fn ended_early() -> Error
    ensures { result ≡ 0 }
{
    Error::with_message(message!(UnexpectedEof, "failed to fill whole buffer"))
}

/// The reader's own error comes before that of the encoding.
pub(crate) fn append_text(text: &mut String, bytes: &[u8], answer: Result<usize>) -> Result<usize>
    ensures { specs.streams.AppendsText text.old text.new bytes.now answer result }
{
    match str::from_utf8(bytes) {
        Ok(more) => {
            text.push_str(more);
            answer
        }
        Err(_) => {
            answer?;
            Err(not_text())
        }
    }
}

/// Copies as many bytes as both have, and returns that count.
#[inline]
pub(super) fn copy_start(source: &[u8], target: &mut [u8]) -> usize
    ensures count { result ≡ min (length source.now) (length target.old) }
    ensures copies { target.new ≡ take (length target.old) source.now ++ drop (length source.now) target.old }
{
    let count = if source.len() < target.len() {
        source.len()
    } else {
        target.len()
    };
    if count == 1 {
        target[0] = source[0];
    } else {
        target
            .split_at_mut(count)
            .0
            .copy_from_slice(source.split_at(count).0);
    }
    count
}

fn take_all<'a>(bytes: &mut &'a [u8]) -> &'a [u8]
    ensures { (result.now ≡ bytes.old.now) × (bytes.new.now ≡ []) }
{
    let (all, none) = bytes.split_at(bytes.len());
    *bytes = none;
    all
}

/// The slice becomes what is still unread.
impl Read for &[u8] {
    ghost read_gives = { λ before old new result after. specs.memory.Copies before.now old new result after.now };

    ghost read_to_end_gives = {
        λ before old new result after. specs.memory.Empties before.now old new result after.now
    };

    ghost read_to_string_gives = {
        λ before old new result after. specs.memory.EmptiesText before.now old new result after.now
    };

    ghost read_exact_gives = { λ before old new result after. specs.memory.Fills before.now old new result after.now };

    #[inline]
    fn read(&mut self, buffer: &mut [u8]) -> Result<usize> {
        let bytes = *self;
        let count = copy_start(bytes, buffer);
        *self = bytes.split_at(count).1;
        Ok(count)
    }

    fn read_to_end(&mut self, bytes: &mut Vec<u8>) -> Result<usize> {
        let rest = take_all(self);
        Vec::extend_from_bytes(bytes, rest);
        Ok(rest.len())
    }

    /// If that isn't UTF-8, it stays unread.
    fn read_to_string(&mut self, text: &mut String) -> Result<usize> {
        let count = append_text(text, *self, Ok(self.len()))?;
        take_all(self);
        Ok(count)
    }

    /// If too little is left, this copies nothing and moves to the end.
    #[inline]
    fn read_exact(&mut self, buffer: &mut [u8]) -> Result<()> {
        if self.len() < buffer.len() {
            take_all(self);
            return Err(ended_early());
        }
        let (taken, rest) = self.split_at(buffer.len());
        buffer.copy_from_slice(taken);
        *self = rest;
        Ok(())
    }

    fn read_vectored(&mut self, buffers: &mut [IoSliceMut<'_>]) -> Result<usize> {
        lists::read_each!(self, buffers)
    }
}

/// The bytes before the end of the queue's buffer.
pub(super) fn front_of(queue: &VecDeque<u8>) -> &[u8]
    ensures { specs.memory.Leads result.now queue.now }
{
    let (front, back) = queue.as_slices();
    if front.len() == 0 { back } else { front }
}

pub(super) fn discard_front(queue: &mut VecDeque<u8>, count: usize)
    ensures { queue.new ≡ drop count queue.old }
{
    queue.skip_front(count.min(queue.len()));
}

impl Read for VecDeque<u8> {
    ghost read_gives = { specs.memory.CopiesFront };

    ghost read_to_end_gives = { specs.memory.Empties };

    ghost read_to_string_gives = { specs.streams.AsText specs.memory.Empties };

    ghost read_exact_gives = { specs.memory.Fills };

    fn read(&mut self, buffer: &mut [u8]) -> Result<usize> {
        let count = copy_start(front_of(self), buffer);
        discard_front(self, count);
        Ok(count)
    }

    fn read_to_end(&mut self, bytes: &mut Vec<u8>) -> Result<usize> {
        let (count, (front, back)) = (self.len(), self.as_slices());
        Vec::extend_from_bytes(bytes, front);
        Vec::extend_from_bytes(bytes, back);
        self.clear();
        Ok(count)
    }

    fn read_to_string(&mut self, text: &mut String) -> Result<usize> {
        let mut bytes = Vec::new();
        let answer = self.read_to_end(&mut bytes);
        append_owned_text(text, bytes, answer)
    }

    fn read_exact(&mut self, buffer: &mut [u8]) -> Result<()> {
        let (count, (front, back)) = (buffer.len(), self.as_slices());
        let copied = copy_start(front, buffer);
        copy_start(back, buffer.split_at_mut(copied).1);
        if self.len() < count {
            self.clear();
            return Err(ended_early());
        }
        discard_front(self, count);
        Ok(())
    }
}

// ---- Pointers

pub trait DynRead {
    #[unconfined]
    fn read(this: MutDyn<'_, Self>, buffer: &mut [u8]) -> Result<usize>;

    #[unconfined]
    fn read_vectored(this: MutDyn<'_, Self>, buffers: &mut [IoSliceMut<'_>]) -> Result<usize>;

    #[unconfined]
    fn read_to_end(this: MutDyn<'_, Self>, bytes: &mut Vec<u8>) -> Result<usize>;

    #[unconfined]
    fn read_to_string(this: MutDyn<'_, Self>, text: &mut String) -> Result<usize>;

    #[unconfined]
    fn read_exact(this: MutDyn<'_, Self>, buffer: &mut [u8]) -> Result<()>;
}

impl<R: Read> Read for &mut R {
    ghost read_gives = { specs.streams.ReadsBehind R-Read.read_gives };

    ghost read_to_end_gives = { specs.streams.ReadsBehind R-Read.read_to_end_gives };

    ghost read_to_string_gives = { specs.streams.ReadsBehind R-Read.read_to_string_gives };

    ghost read_exact_gives = { specs.streams.ReadsBehind R-Read.read_exact_gives };

    fn read(&mut self, buffer: &mut [u8]) -> Result<usize> {
        R::read(&mut **self, buffer)
    }

    fn read_to_end(&mut self, bytes: &mut Vec<u8>) -> Result<usize> {
        R::read_to_end(&mut **self, bytes)
    }

    fn read_to_string(&mut self, text: &mut String) -> Result<usize> {
        R::read_to_string(&mut **self, text)
    }

    fn read_exact(&mut self, buffer: &mut [u8]) -> Result<()> {
        R::read_exact(&mut **self, buffer)
    }

    fn read_vectored(&mut self, buffers: &mut [IoSliceMut<'_>]) -> Result<usize> {
        R::read_vectored(&mut **self, buffers)
    }
}

impl<R: Read> Read for Box<R> {
    ghost read_gives = { R-Read.read_gives };

    ghost read_to_end_gives = { R-Read.read_to_end_gives };

    ghost read_to_string_gives = { R-Read.read_to_string_gives };

    ghost read_exact_gives = { R-Read.read_exact_gives };

    fn read(&mut self, buffer: &mut [u8]) -> Result<usize> {
        R::read(&mut **self, buffer)
    }

    fn read_to_end(&mut self, bytes: &mut Vec<u8>) -> Result<usize> {
        R::read_to_end(&mut **self, bytes)
    }

    fn read_to_string(&mut self, text: &mut String) -> Result<usize> {
        R::read_to_string(&mut **self, text)
    }

    fn read_exact(&mut self, buffer: &mut [u8]) -> Result<()> {
        R::read_exact(&mut **self, buffer)
    }

    fn read_vectored(&mut self, buffers: &mut [IoSliceMut<'_>]) -> Result<usize> {
        R::read_vectored(&mut **self, buffers)
    }
}
