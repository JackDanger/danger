// Modified by Anthropic, 2026-12-14

use crate::boxed::Box;
use crate::collections::VecDeque;
use crate::io::read::{append_text, discard_front, front_of};
use crate::io::{Lines, Read, Result, Split};
use crate::object::MutDyn;
use crate::string::String;
use crate::vec::Vec;
use core::slice::words::find_byte;

/// A reader that has a buffer, so that it can look ahead.
#[default_in_dyn]
pub trait BufRead: Read {
    ghost fill_buf_gives: { specs.streams.Giving Self (specs.RefValue (List ℕ)) } = { λ _ _ _. ⊤ };

    ghost consume_gives: { specs.streams.Consuming Self } = { λ _ _ _. ⊤ };

    ghost read_until_gives: { (delimiter : ℕ) → specs.streams.Reading Self ℕ } = { λ _ _ _ _ _ _. ⊤ };

    ghost skip_until_gives: { (delimiter : ℕ) → specs.streams.Giving Self ℕ } = { λ _ _ _ _. ⊤ };

    ghost read_line_gives: { specs.streams.Reading Self ℕ } = { λ _ _ _ _ _. ⊤ };

    /// The buffered bytes, after reading more if there were none. They are empty at the end.
    fn fill_buf(&mut self) -> Result<&[u8]>
        ensures { fill_buf_gives self.old result self.new };

    /// Marks the first of the buffered bytes as read.
    fn consume(&mut self, count: usize)
        ensures { consume_gives self.old count self.new };

    /// Appends the bytes up to and including the delimiter, or all that are left.
    #[partial]
    fn read_until(&mut self, delimiter: u8, bytes: &mut Vec<u8>) -> Result<usize>
        ensures { read_until_gives delimiter self.old bytes.old bytes.new result self.new }
    {
        append_until(self, delimiter, bytes)
    }

    #[partial]
    fn skip_until(&mut self, delimiter: u8) -> Result<usize>
        ensures { skip_until_gives delimiter self.old result self.new }
    {
        skip_past(self, delimiter)
    }

    /// The line keeps its line break.
    #[partial]
    fn read_line(&mut self, text: &mut String) -> Result<usize>
        ensures { read_line_gives self.old text.old text.new result self.new }
    {
        append_line(self, text)
    }

    final fn split(self, delimiter: u8) -> Split<Self>
        ensures { result ≡ record { inner = self; delimiter = delimiter } }
        total_if { ⊤ }
        panics_only_if { ⊥ }
    {
        Split {
            inner: self,
            delimiter,
        }
    }

    final fn lines(self) -> Lines<Self>
        ensures { result ≡ self }
        total_if { ⊤ }
        panics_only_if { ⊥ }
    {
        Lines { inner: self }
    }
}

#[partial]
pub(super) fn append_until<R: BufRead>(
    reader: &mut R,
    delimiter: u8,
    bytes: &mut Vec<u8>,
) -> Result<usize>
    ensures {
        specs.streams.ReadsUntil R-BufRead.fill_buf_gives R-BufRead.consume_gives delimiter
          reader.old bytes.old bytes.new result reader.new
    }
    panics_only_if {
        specs.ending.FillsPanic R-BufRead.fill_buf_gives (R-BufRead.fill_buf-allows this-call)
          (R-BufRead.consume-allows this-call)
    }
{
    let start = bytes.len();
    advance(reader, delimiter, bytes, true)?;
    Ok(bytes.len() - start)
}

#[partial]
pub(super) fn skip_past<R: BufRead>(reader: &mut R, delimiter: u8) -> Result<usize>
    ensures {
        specs.streams.SkipsUntil R-BufRead.fill_buf_gives R-BufRead.consume_gives delimiter
          reader.old result reader.new
    }
{
    advance(reader, delimiter, &mut Vec::new(), false)
}

#[partial]
pub(super) fn append_line<R: BufRead>(reader: &mut R, text: &mut String) -> Result<usize>
    ensures {
        specs.streams.AsText (specs.streams.ReadsUntil R-BufRead.fill_buf_gives R-BufRead.consume_gives 10)
          reader.old text.old text.new result reader.new
    }
    panics_only_if {
        specs.ending.FillsPanic R-BufRead.fill_buf_gives (R-BufRead.fill_buf-allows this-call)
          (R-BufRead.consume-allows this-call)
    }
{
    let mut bytes = Vec::new();
    match reader.fill_buf() {
        Ok(buffered) => {
            // A line that is all in the buffer is copied only once.
            let part = through(buffered, b'\n');
            let count = part.len();
            if count == 0 || part[count - 1] == b'\n' {
                let answer = append_text(text, part, Ok(count));
                reader.consume(count);
                return answer;
            }
            Vec::extend_from_bytes(&mut bytes, part);
            reader.consume(count);
        }
        Err(error) => error.unless_interrupted()?,
    }
    let answer = match advance(reader, b'\n', &mut bytes, true) {
        Ok(_) => Ok(bytes.len()),
        Err(error) => Err(error),
    };
    append_text(text, bytes.as_slice(), answer)
}

/// Moves past the next delimiter, and returns how many bytes that was. It panics if that count overflows.
#[partial]
fn advance<R: BufRead>(
    reader: &mut R,
    delimiter: u8,
    bytes: &mut Vec<u8>,
    keeps: bool,
) -> Result<usize>
    ensures {
        (got : List ℕ)
        × specs.streams.GoesThrough R-BufRead.fill_buf_gives R-BufRead.consume_gives delimiter
            reader.old got (specs.streams.without_value result) reader.new
        × ((count : ℕ) → result ≡ Ok count → count ≡ length got)
        × (keeps ≡ true → bytes.new ≡ bytes.old ++ got)
    }
    panics_only_if {
        specs.ending.FillsPanic R-BufRead.fill_buf_gives (R-BufRead.fill_buf-allows this-call)
          (R-BufRead.consume-allows this-call)
        ⊎ (keeps ≡ false)
    }
{
    let mut total: usize = 0;
    loop {
        let part = match reader.fill_buf() {
            Ok(buffered) => through(buffered, delimiter),
            Err(error) => {
                error.unless_interrupted()?;
                continue;
            }
        };
        if keeps {
            Vec::extend_from_bytes(bytes, part);
        }

        let count = part.len();
        let is_last = count == 0 || part[count - 1] == delimiter;
        reader.consume(count);
        core::assert!(total <= !0 - count);
        total += count;
        if is_last {
            return Ok(total);
        }
    }
}

pub(super) fn through(bytes: &[u8], delimiter: u8) -> &[u8]
    ensures is { result.now ≡ specs.streams.through delimiter bytes.now }
    ensures fits { length result.now ≤ length bytes.now }
{
    let Some(index) = find_byte(delimiter, bytes) else { return bytes };
    bytes.split_at(index + 1).0
}

impl BufRead for &[u8] {
    ghost fill_buf_gives = { λ before result after. (result ≡ Ok before) × (after ≡ before) };

    ghost consume_gives = { λ before count after. after.now ≡ drop count before.now };

    ghost read_until_gives = {
        λ delimiter before old new result after.
          specs.memory.TakesThrough delimiter before.now old new result after.now
    };

    ghost skip_until_gives = {
        λ delimiter before result after. specs.memory.SkipsThrough delimiter before.now result after.now
    };

    ghost read_line_gives = {
        λ before old new result after.
          specs.streams.AsText (specs.memory.TakesThrough 10) before.now old new result after.now
    };

    #[inline]
    fn fill_buf(&mut self) -> Result<&[u8]> {
        Ok(*self)
    }

    #[inline]
    fn consume(&mut self, count: usize)
        panics_only_if { length self.old.now < count }
    {
        *self = (*self).get(count..).unwrap();
    }

    fn read_until(&mut self, delimiter: u8, bytes: &mut Vec<u8>) -> Result<usize> {
        let part = through(*self, delimiter);
        Vec::extend_from_bytes(bytes, part);
        self.consume(part.len());
        Ok(part.len())
    }

    fn skip_until(&mut self, delimiter: u8) -> Result<usize> {
        let count = through(*self, delimiter).len();
        self.consume(count);
        Ok(count)
    }

    fn read_line(&mut self, text: &mut String) -> Result<usize> {
        let line = through(*self, b'\n');
        self.consume(line.len());
        append_text(text, line, Ok(line.len()))
    }
}

impl BufRead for VecDeque<u8> {
    ghost fill_buf_gives = { specs.memory.ShowsFront };

    ghost consume_gives = { specs.memory.Skips };

    ghost read_until_gives = { specs.memory.TakesThrough };

    ghost skip_until_gives = { specs.streams.SkipsUntil specs.memory.ShowsFront specs.memory.Skips };

    ghost read_line_gives = { specs.streams.AsText (specs.memory.TakesThrough 10) };

    #[partial]
    #[never_panics]
    fn read_until(&mut self, delimiter: u8, bytes: &mut Vec<u8>) -> Result<usize> {
        append_until(self, delimiter, bytes)
    }

    #[partial]
    fn skip_until(&mut self, delimiter: u8) -> Result<usize> {
        skip_past(self, delimiter)
    }

    #[partial]
    #[never_panics]
    fn read_line(&mut self, text: &mut String) -> Result<usize> {
        append_line(self, text)
    }

    #[inline]
    fn fill_buf(&mut self) -> Result<&[u8]> {
        Ok(front_of(self))
    }

    #[inline]
    fn consume(&mut self, count: usize)
        panics_only_if { length self.old < count }
    {
        core::assert!(count <= self.len());
        discard_front(self, count);
    }
}

// ---- Pointers

pub trait DynBufRead {
    #[unconfined]
    fn fill_buf<'a>(this: MutDyn<'a, Self>) -> Result<&'a [u8]>
    where
        Self: 'a;

    fn consume(this: MutDyn<'_, Self>, count: usize);

    #[unconfined]
    fn read_until(this: MutDyn<'_, Self>, delimiter: u8, bytes: &mut Vec<u8>) -> Result<usize>;

    #[unconfined]
    fn skip_until(this: MutDyn<'_, Self>, delimiter: u8) -> Result<usize>;

    #[unconfined]
    fn read_line(this: MutDyn<'_, Self>, text: &mut String) -> Result<usize>;
}

impl<R: BufRead> BufRead for &mut R {
    ghost fill_buf_gives = { specs.streams.GivesBehind R-BufRead.fill_buf_gives };

    ghost consume_gives = { λ before count. specs.streams.Behind (λ it. R-BufRead.consume_gives it count) before };

    ghost read_until_gives = { λ delimiter. specs.streams.ReadsBehind (R-BufRead.read_until_gives delimiter) };

    ghost skip_until_gives = { λ delimiter. specs.streams.GivesBehind (R-BufRead.skip_until_gives delimiter) };

    ghost read_line_gives = { specs.streams.ReadsBehind R-BufRead.read_line_gives };

    fn fill_buf(&mut self) -> Result<&[u8]> {
        R::fill_buf(&mut **self)
    }

    fn consume(&mut self, count: usize)
        total_if { specs.ending.Ends (R-BufRead.consume-total_if this-call) }
        panics_only_if {
            (last : R) × R-BufRead.consume-allows this-call (record { old = self.old.old; new = last }) count panic
        }
    {
        R::consume(&mut **self, count)
    }

    fn read_until(&mut self, delimiter: u8, bytes: &mut Vec<u8>) -> Result<usize> {
        R::read_until(&mut **self, delimiter, bytes)
    }

    fn skip_until(&mut self, delimiter: u8) -> Result<usize> {
        R::skip_until(&mut **self, delimiter)
    }

    fn read_line(&mut self, text: &mut String) -> Result<usize> {
        R::read_line(&mut **self, text)
    }
}

impl<R: BufRead> BufRead for Box<R> {
    ghost fill_buf_gives = { R-BufRead.fill_buf_gives };

    ghost consume_gives = { R-BufRead.consume_gives };

    ghost read_until_gives = { R-BufRead.read_until_gives };

    ghost skip_until_gives = { R-BufRead.skip_until_gives };

    ghost read_line_gives = { R-BufRead.read_line_gives };

    fn fill_buf(&mut self) -> Result<&[u8]> {
        R::fill_buf(&mut **self)
    }

    fn consume(&mut self, count: usize)
        total_if { specs.ending.Ends (R-BufRead.consume-total_if this-call) }
        panics_only_if {
            (last : R) × R-BufRead.consume-allows this-call (record { old = self.old; new = last }) count panic
        }
    {
        R::consume(&mut **self, count)
    }

    fn read_until(&mut self, delimiter: u8, bytes: &mut Vec<u8>) -> Result<usize> {
        R::read_until(&mut **self, delimiter, bytes)
    }

    fn skip_until(&mut self, delimiter: u8) -> Result<usize> {
        R::skip_until(&mut **self, delimiter)
    }

    fn read_line(&mut self, text: &mut String) -> Result<usize> {
        R::read_line(&mut **self, text)
    }
}
