// Modified by Anthropic, 2026-12-14

use core::marker::Model;
use core::result;
use core::slice::words::rfind_byte;
use crate::error;
use crate::fmt::{self, Debug, Display, Formatter};
use crate::guard::{Finish, Guard};
use crate::io::adapters::excess;
use crate::io::buf_reader::Usage;
use crate::io::output::write_from;
use crate::io::{DEFAULT_CAPACITY, Error, ErrorKind, IoSlice, Message, Result, Seek, SeekFrom, Write, lists};
use crate::vec::Vec;

/// A writer that gathers small writes for another. Dropping it writes the rest, and ignores any error.
pub struct BufWriter<W: Write>(Guard<Buffered<W>>);

#[derive(Drop)]
struct Buffered<W> {
    inner: W,
    pending: Vec<u8>,
    capacity: usize,
}

impl<W: Write> Model for BufWriter<W> {
    ghost Value = { specs.buffers.Writer W };

    ghost BufWriter = {
        λ guard. let it = guard.field-0.value in
          record { inner = it.inner; pending = it.pending; capacity = it.capacity }
    };
}

impl<W: Write> BufWriter<W> {
    pub fn new(inner: W) -> BufWriter<W>
        ensures { result ≡ record { inner = inner; pending = []; capacity = 8192 } }
    {
        BufWriter::with_capacity(DEFAULT_CAPACITY, inner)
    }

    pub fn with_capacity(capacity: usize, inner: W) -> BufWriter<W>
        ensures { result ≡ record { inner = inner; pending = []; capacity = capacity } }
    {
        BufWriter(Guard::new(Buffered {
            inner,
            pending: Vec::with_capacity(capacity),
            capacity,
        }))
    }

    /// What hasn't been passed on yet.
    pub fn buffer(&self) -> &[u8]
        ensures { result.now ≡ self.now.pending }
        total_if { ⊤ }
        panics_only_if { ⊥ }
    {
        self.0.pending.as_slice()
    }

    pub fn capacity(&self) -> usize
        ensures { result ≡ self.now.capacity }
        total_if { ⊤ }
        panics_only_if { ⊥ }
    {
        self.0.capacity
    }

    pub fn get_ref(&self) -> &W
        ensures { result.now ≡ self.now.inner }
    {
        &self.0.inner
    }

    pub fn get_mut(&mut self) -> &mut W
        ensures before { result.old ≡ self.old.inner }
        ensures after { self.new ≡ record self.old { inner = result.new } }
        total_if { ⊤ }
        panics_only_if { ⊥ }
    {
        &mut self.0.inner
    }

    /// This writes the buffer first.
    pub fn into_inner(mut self) -> result::Result<W, IntoInnerError<BufWriter<W>>>
        ensures { specs.buffers.Unwraps W-Write.write_gives self result }
        total_if { specs.ending.WritesEnd W-Write.write_gives (W-Write.write-total_if this-call) }
        panics_only_if { specs.ending.WritesPanic W-Write.write_gives (W-Write.write-allows this-call) }
    {
        if let Err(error) = self.write_pending() {
            return Err(IntoInnerError(self, error));
        }
        let BufWriter(guard) = self;
        let Buffered {
            inner,
            pending: _pending,
            capacity: _,
        } = guard.into_inner();
        Ok(inner)
    }

    /// This writes nothing. A panic ends the program, so the buffer is always whole.
    pub fn into_parts(self) -> (W, result::Result<Vec<u8>, WriterPanicked>)
        ensures { (result.0 ≡ self.inner) × (result.1 ≡ Ok self.pending) }
        total_if { ⊤ }
        panics_only_if { ⊥ }
    {
        let BufWriter(guard) = self;
        let Buffered {
            inner,
            pending,
            capacity: _,
        } = guard.into_inner();
        (inner, Ok(pending))
    }

    #[inline]
    fn room(&self) -> usize
        ensures { result ≡ specs.buffers.room self.now }
        total_if { ⊤ }
        panics_only_if { ⊥ }
    {
        excess(self.0.capacity, self.0.pending.len())
    }

    #[inline(never)]
    fn write_all_past_room(&mut self, bytes: &[u8]) -> Result<()>
        ensures {
            specs.buffers.WritesAllBuffered W-Write.write_gives W-Write.write_all_gives
              self.old bytes.now result self.new
        }
        total_if {
            specs.ending.WritesEnd W-Write.write_gives (W-Write.write-total_if this-call)
            × specs.ending.Ends (W-Write.write_all-total_if this-call)
        }
        panics_only_if {
            specs.ending.WritesPanic W-Write.write_gives (W-Write.write-allows this-call)
            ⊎ specs.ending.Panics (W-Write.write_all-allows this-call)
        }
    {
        self.make_room(bytes.len())?;
        if bytes.len() >= self.capacity() {
            return self.get_mut().write_all(bytes);
        }
        self.gather(bytes);
        Ok(())
    }

    /// On an error, the buffer keeps what wasn't written.
    fn write_pending(&mut self) -> Result<()>
        ensures { specs.buffers.Drains W-Write.write_gives self.old result self.new }
        total_if { specs.ending.WritesEnd W-Write.write_gives (W-Write.write-total_if this-call) }
        panics_only_if { specs.ending.WritesPanic W-Write.write_gives (W-Write.write-allows this-call) }
    {
        let Buffered {
            inner,
            pending,
            capacity: _,
        } = &mut *self.0;
        let mut rest = pending.as_slice();
        let answer = write_from(inner, &mut rest, NOT_EMPTIED);
        let left = rest.len();
        keep_last(pending, left);
        answer
    }

    fn make_room(&mut self, count: usize) -> Result<()>
        ensures { specs.buffers.MakesRoom W-Write.write_gives count self.old result self.new }
        total_if { specs.ending.WritesEnd W-Write.write_gives (W-Write.write-total_if this-call) }
        panics_only_if { specs.ending.WritesPanic W-Write.write_gives (W-Write.write-allows this-call) }
    {
        if count > self.room() {
            self.write_pending()
        } else {
            Ok(())
        }
    }

    #[inline]
    fn gather(&mut self, bytes: &[u8])
        ensures { self.new ≡ record self.old { pending = self.old.pending ++ bytes.now } }
        total_if { ⊤ }
        panics_only_if { ⊥ }
    {
        Vec::extend_from_bytes(&mut self.0.pending, bytes);
    }
}

const NOT_EMPTIED: &Message = &Message { kind: ErrorKind::WriteZero, text: "failed to write the buffered data" };

fn keep_last(bytes: &mut Vec<u8>, count: usize)
    requires { count ≤ length bytes.old }
    ensures { bytes.new ≡ drop (length bytes.old - count) bytes.old }
{
    let start = bytes.len() - count;
    let items = bytes.as_mut_slice();
    let mut index = 0;
    while index < count {
        items[index] = items[start + index];
        index += 1;
    }
    bytes.truncate(count);
}

impl<W: Write> Write for BufWriter<W> {
    ghost write_gives = { specs.buffers.WritesBuffered W-Write.write_gives };

    ghost flush_gives = { specs.buffers.DrainsFor W-Write.write_gives W-Write.flush_gives };

    ghost write_all_gives = { specs.buffers.WritesAllBuffered W-Write.write_gives W-Write.write_all_gives };

    /// A write that would fill the buffer skips it.
    fn write(&mut self, bytes: &[u8]) -> Result<usize>
        total_if { specs.ending.WritesEnd W-Write.write_gives (W-Write.write-total_if this-call) }
        panics_only_if { specs.ending.WritesPanic W-Write.write_gives (W-Write.write-allows this-call) }
    {
        self.make_room(bytes.len())?;
        if bytes.len() >= self.capacity() {
            return self.get_mut().write(bytes);
        }
        self.gather(bytes);
        Ok(bytes.len())
    }

    fn flush(&mut self) -> Result<()>
        total_if {
            specs.ending.WritesEnd W-Write.write_gives (W-Write.write-total_if this-call)
            × ((inner : _) → W-Write.flush-total_if this-call inner)
        }
        panics_only_if {
            specs.ending.WritesPanic W-Write.write_gives (W-Write.write-allows this-call)
            ⊎ ((inner : _) × W-Write.flush-allows this-call inner panic)
        }
    {
        self.write_pending()?;
        self.get_mut().flush()
    }

    #[inline]
    fn write_all(&mut self, bytes: &[u8]) -> Result<()>
        total_if {
            specs.ending.WritesEnd W-Write.write_gives (W-Write.write-total_if this-call)
            × specs.ending.Ends (W-Write.write_all-total_if this-call)
        }
        panics_only_if {
            specs.ending.WritesPanic W-Write.write_gives (W-Write.write-allows this-call)
            ⊎ specs.ending.Panics (W-Write.write_all-allows this-call)
        }
    {
        if bytes.len() >= self.room() {
            return self.write_all_past_room(bytes);
        }
        self.gather(bytes);
        Ok(())
    }

    fn write_vectored(&mut self, buffers: &[IoSlice<'_>]) -> Result<usize>
        total_if {
            specs.ending.WritesEnd W-Write.write_gives (W-Write.write-total_if this-call)
            × specs.ending.Ends (W-Write.write_vectored-total_if this-call)
        }
        panics_only_if {
            specs.ending.WritesPanic W-Write.write_gives (W-Write.write-allows this-call)
            ⊎ specs.ending.Panics (W-Write.write_vectored-allows this-call)
        }
    {
        let size = lists::total_size(buffers);
        self.make_room(size)?;
        if size >= self.capacity() {
            return self.get_mut().write_vectored(buffers);
        }
        self.0.pending.write_vectored(buffers)
    }
}

impl<W: Write + Seek> Seek for BufWriter<W> {
    ghost seek_gives = { specs.buffers.SeeksDrained W-Write.write_gives W-Seek.seek_gives };

    ghost rewind_gives = { specs.seeking.Rewinds (specs.buffers.SeeksDrained W-Write.write_gives W-Seek.seek_gives) };

    ghost stream_position_gives = {
        specs.seeking.Tells (specs.buffers.SeeksDrained W-Write.write_gives W-Seek.seek_gives)
    };

    ghost seek_relative_gives = {
        specs.seeking.GoesBy (specs.buffers.SeeksDrained W-Write.write_gives W-Seek.seek_gives)
    };

    fn seek(&mut self, position: SeekFrom) -> Result<u64>
        total_if {
            specs.ending.WritesEnd W-Write.write_gives (W-Write.write-total_if this-call)
            × specs.ending.Ends (W-Seek.seek-total_if this-call)
        }
        panics_only_if {
            specs.ending.WritesPanic W-Write.write_gives (W-Write.write-allows this-call)
            ⊎ specs.ending.Panics (W-Seek.seek-allows this-call)
        }
    {
        self.write_pending()?;
        self.get_mut().seek(position)
    }

    fn rewind(&mut self) -> Result<()>
        total_if {
            specs.ending.WritesEnd W-Write.write_gives (W-Write.write-total_if this-call)
            × specs.ending.Ends (W-Seek.seek-total_if this-call)
        }
        panics_only_if {
            specs.ending.WritesPanic W-Write.write_gives (W-Write.write-allows this-call)
            ⊎ specs.ending.Panics (W-Seek.seek-allows this-call)
        }
    {
        self.seek(SeekFrom::Start(0))?;
        Ok(())
    }

    fn stream_position(&mut self) -> Result<u64>
        total_if {
            specs.ending.WritesEnd W-Write.write_gives (W-Write.write-total_if this-call)
            × specs.ending.Ends (W-Seek.seek-total_if this-call)
        }
        panics_only_if {
            specs.ending.WritesPanic W-Write.write_gives (W-Write.write-allows this-call)
            ⊎ specs.ending.Panics (W-Seek.seek-allows this-call)
        }
    {
        self.seek(SeekFrom::Current(0))
    }

    fn seek_relative(&mut self, offset: i64) -> Result<()>
        total_if {
            specs.ending.WritesEnd W-Write.write_gives (W-Write.write-total_if this-call)
            × specs.ending.Ends (W-Seek.seek-total_if this-call)
        }
        panics_only_if {
            specs.ending.WritesPanic W-Write.write_gives (W-Write.write-allows this-call)
            ⊎ specs.ending.Panics (W-Seek.seek-allows this-call)
        }
    {
        self.seek(SeekFrom::Current(offset))?;
        Ok(())
    }
}

impl<W: Write + Drop> Drop for BufWriter<W> {
    ghost dropped = { λ it. specs.buffers.EndsDrained W-Write.write_gives W-Drop.dropped it.inner it.pending };

    fn drop(&mut self)
        total_if {
            specs.ending.WritesEnd W-Write.write_gives (W-Write.write-total_if this-call)
            × ((inner : W) → W-Drop.drop-total_if this-call inner)
        }
        panics_only_if {
            specs.ending.WritesPanic W-Write.write_gives (W-Write.write-allows this-call)
            ⊎ ((inner : W) × W-Drop.drop-allows this-call inner panic)
        };
}

impl<W: Write + Drop> Finish for Buffered<W> {
    ghost finish_gives = { λ it. specs.buffers.EndsDrained W-Write.write_gives W-Drop.dropped it.inner it.pending };

    fn finish(self)
        total_if {
            specs.ending.WritesEnd W-Write.write_gives (W-Write.write-total_if this-call)
            × ((inner : W) → W-Drop.drop-total_if this-call inner)
        }
        panics_only_if {
            specs.ending.WritesPanic W-Write.write_gives (W-Write.write-allows this-call)
            ⊎ ((inner : W) × W-Drop.drop-allows this-call inner panic)
        }
    {
        let Buffered {
            mut inner,
            pending,
            capacity: _,
        } = self;
        let _ignored = write_from(&mut inner, &mut pending.as_slice(), NOT_EMPTIED);
    }
}

impl<W: Write + Debug> Debug for BufWriter<W> {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        let usage = Usage(self.0.pending.len(), self.0.capacity);
        f.debug_struct("BufWriter")
            .field("writer", &self.0.inner)
            .field("buffer", &usage)
            .finish()
    }
}

/// A writer that passes on each line once it is complete.
#[derive(Debug)]
pub struct LineWriter<W: Write>(BufWriter<W>);

impl<W: Write + Drop> Drop for LineWriter<W> {
    ghost dropped = { λ it. specs.buffers.EndsDrained W-Write.write_gives W-Drop.dropped it.inner it.pending };

    fn drop(&mut self)
        total_if {
            specs.ending.WritesEnd W-Write.write_gives (W-Write.write-total_if this-call)
            × ((inner : W) → W-Drop.drop-total_if this-call inner)
        }
        panics_only_if {
            specs.ending.WritesPanic W-Write.write_gives (W-Write.write-allows this-call)
            ⊎ ((inner : W) × W-Drop.drop-allows this-call inner panic)
        };
}

impl<W: Write> Model for LineWriter<W> {
    ghost Value = { specs.buffers.Writer W };

    ghost LineWriter = { λ writer. writer };
}

impl<W: Write> LineWriter<W> {
    pub fn new(inner: W) -> LineWriter<W>
        ensures { result ≡ record { inner = inner; pending = []; capacity = 1024 } }
    {
        LineWriter::with_capacity(1024, inner)
    }

    pub fn with_capacity(capacity: usize, inner: W) -> LineWriter<W>
        ensures { result ≡ record { inner = inner; pending = []; capacity = capacity } }
    {
        LineWriter(BufWriter::with_capacity(capacity, inner))
    }

    pub fn get_ref(&self) -> &W
        ensures { result.now ≡ self.now.inner }
    {
        self.0.get_ref()
    }

    pub fn get_mut(&mut self) -> &mut W
        ensures before { result.old ≡ self.old.inner }
        ensures after { self.new ≡ record self.old { inner = result.new } }
    {
        self.0.get_mut()
    }

    pub fn into_inner(self) -> result::Result<W, IntoInnerError<LineWriter<W>>>
        ensures { specs.buffers.Unwraps W-Write.write_gives self result }
        total_if { specs.ending.WritesEnd W-Write.write_gives (W-Write.write-total_if this-call) }
        panics_only_if { specs.ending.WritesPanic W-Write.write_gives (W-Write.write-allows this-call) }
    {
        let LineWriter(writer) = self;
        match writer.into_inner() {
            Ok(inner) => Ok(inner),
            Err(IntoInnerError(writer, error)) => Err(IntoInnerError(LineWriter(writer), error)),
        }
    }
}

impl<W: Write> Write for LineWriter<W> {
    ghost write_gives = { specs.buffers.WritesLines W-Write.write_gives };

    ghost flush_gives = { specs.buffers.DrainsFor W-Write.write_gives W-Write.flush_gives };

    ghost write_all_gives = { specs.buffers.WritesAllLines W-Write.write_gives W-Write.write_all_gives };

    /// It buffers what follows the last line only if every line was written, and only as much as fits.
    fn write(&mut self, bytes: &[u8]) -> Result<usize>
        total_if { specs.ending.WritesEnd W-Write.write_gives (W-Write.write-total_if this-call) }
        panics_only_if { specs.ending.WritesPanic W-Write.write_gives (W-Write.write-allows this-call) }
    {
        let (lines, rest) = split_after_lines(bytes);
        if lines.len() == 0 {
            return self.0.write(rest);
        }
        let written = write_through(&mut self.0, lines)?;
        if written < lines.len() {
            return Ok(written);
        }
        let kept = rest.split_at(self.0.room().min(rest.len())).0;
        self.0.gather(kept);
        core::assert!(written <= !0 - kept.len());
        Ok(written + kept.len())
    }

    /// Unlike `write`, this passes on a line's buffered start and its end together.
    fn write_all(&mut self, bytes: &[u8]) -> Result<()>
        total_if {
            specs.ending.WritesEnd W-Write.write_gives (W-Write.write-total_if this-call)
            × specs.ending.Ends (W-Write.write_all-total_if this-call)
        }
        panics_only_if {
            specs.ending.WritesPanic W-Write.write_gives (W-Write.write-allows this-call)
            ⊎ specs.ending.Panics (W-Write.write_all-allows this-call)
        }
    {
        let (lines, rest) = split_after_lines(bytes);
        pass_lines(&mut self.0, lines)?;
        self.0.write_all(rest)
    }

    fn flush(&mut self) -> Result<()>
        total_if {
            specs.ending.WritesEnd W-Write.write_gives (W-Write.write-total_if this-call)
            × ((inner : _) → W-Write.flush-total_if this-call inner)
        }
        panics_only_if {
            specs.ending.WritesPanic W-Write.write_gives (W-Write.write-allows this-call)
            ⊎ ((inner : _) × W-Write.flush-allows this-call inner panic)
        }
    {
        self.0.flush()
    }

    /// Like `write`, but it splits no buffer.
    fn write_vectored(&mut self, buffers: &[IoSlice<'_>]) -> Result<usize>
        total_if {
            specs.ending.WritesEnd W-Write.write_gives (W-Write.write-total_if this-call)
            × specs.ending.Ends (W-Write.write_vectored-total_if this-call)
        }
        panics_only_if {
            specs.ending.WritesPanic W-Write.write_gives (W-Write.write-allows this-call)
            ⊎ specs.ending.Panics (W-Write.write_vectored-allows this-call)
        }
    {
        let (lines, rest) = lists::split_after_lines(buffers);
        if lines.len() == 0 {
            return self.0.write_vectored(rest);
        }
        self.0.write_pending()?;
        let written = self.0.get_mut().write_vectored(lines)?;
        if written < lists::total_size(lines) || lists::total_size(rest) > self.0.room() {
            return Ok(written);
        }
        let kept = self.0.0.pending.write_vectored(rest)?;
        Ok(written.saturating_add(kept))
    }
}

fn write_through<W: Write>(writer: &mut BufWriter<W>, bytes: &[u8]) -> Result<usize>
    ensures {
        specs.buffers.DrainsFor W-Write.write_gives (λ inner. W-Write.write_gives inner bytes.now)
          writer.old result writer.new
    }
    total_if { specs.ending.WritesEnd W-Write.write_gives (W-Write.write-total_if this-call) }
    panics_only_if { specs.ending.WritesPanic W-Write.write_gives (W-Write.write-allows this-call) }
{
    writer.write_pending()?;
    writer.get_mut().write(bytes)
}

fn pass_lines<W: Write>(writer: &mut BufWriter<W>, lines: &[u8]) -> Result<()>
    ensures {
        specs.buffers.PassesLines W-Write.write_gives W-Write.write_all_gives writer.old lines.now result writer.new
    }
    total_if {
        specs.ending.WritesEnd W-Write.write_gives (W-Write.write-total_if this-call)
        × specs.ending.Ends (W-Write.write_all-total_if this-call)
    }
    panics_only_if {
        specs.ending.WritesPanic W-Write.write_gives (W-Write.write-allows this-call)
        ⊎ specs.ending.Panics (W-Write.write_all-allows this-call)
    }
{
    if lines.len() == 0 {
        return Ok(());
    }
    if writer.buffer().len() == 0 {
        return writer.get_mut().write_all(lines);
    }
    writer.write_all(lines)?;
    writer.write_pending()
}

fn split_after_lines(bytes: &[u8]) -> (&[u8], &[u8])
    ensures { specs.buffers.SplitsLines bytes.now result.0.now result.1.now }
{
    let Some(index) = rfind_byte(b'\n', bytes) else { return bytes.split_at(0) };
    bytes.split_at(index + 1)
}

/// A writer that couldn't empty its buffer, and why.
#[derive(Debug, Drop)]
pub struct IntoInnerError<W>(W, Error);

impl<W> Model for IntoInnerError<W> {
    ghost Value = { W × ℕ };

    ghost IntoInnerError = { λ writer error. (writer, error) };
}

impl<W> IntoInnerError<W> {
    pub fn error(&self) -> &Error
        ensures { result.now ≡ self.now.1 }
    {
        &self.1
    }

    pub fn into_inner(self) -> W
        ensures { result ≡ self.0 }
    {
        self.0
    }

    pub fn into_error(self) -> Error
    where
        W: Drop,
        ensures { result ≡ self.1 }
    {
        self.1
    }

    pub fn into_parts(self) -> (Error, W)
        ensures { result ≡ (self.1, self.0) }
    {
        (self.1, self.0)
    }
}

impl<W: Drop> From<IntoInnerError<W>> for Error {
    fn from(error: IntoInnerError<W>) -> Error {
        error.into_error()
    }
}

impl<W> Display for IntoInnerError<W> {
    #[partial]
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        Display::fmt(&self.1, f)
    }
}

impl<W: Debug> error::Error for IntoInnerError<W> {}

/// A buffer whose writer panicked while it took a part. None is ever made, since a panic ends the program.
#[derive(Debug, Drop)]
pub struct WriterPanicked {
    buffer: Vec<u8>,
}

impl WriterPanicked {
    pub fn into_inner(self) -> Vec<u8> {
        self.buffer
    }
}

impl Display for WriterPanicked {
    ghost shows = { λ _. Some specs.fmt.message };

    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.pad_message("the writer panicked, so it isn't known what was written")
    }
}

impl error::Error for WriterPanicked {}
