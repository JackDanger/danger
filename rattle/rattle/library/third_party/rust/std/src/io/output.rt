// Modified by Anthropic, 2026-12-14

use crate::fmt;
use crate::fmt::pieces::Takes;
use core::mem;
use crate::boxed::Box;
use crate::collections::VecDeque;
use crate::io::read::copy_start;
use crate::io::{Error, ErrorKind, IoSlice, Message, Result, lists};
use crate::object::MutDyn;
use crate::vec::Vec;

/// Each member relates the writer before a call, the bytes, the result and the writer after.
#[default_in_dyn]
pub trait Write {
    ghost write_gives: { specs.streams.Writing Self ℕ } = { λ _ _ _ _. ⊤ };

    ghost flush_gives: { specs.streams.Giving Self ⊤ } = { λ _ _ _. ⊤ };

    ghost write_all_gives: { specs.streams.Writing Self ⊤ } = { λ _ _ _ _. ⊤ };

    /// Writes the start of the bytes, and returns how many that was.
    fn write(&mut self, bytes: &[u8]) -> Result<usize>
        ensures { write_gives self.old bytes.now result self.new };

    fn flush(&mut self) -> Result<()>
        ensures { flush_gives self.old result self.new };

    /// `write`, from the buffers in order. By default it uses only the first that isn't empty.
    fn write_vectored(&mut self, buffers: &[IoSlice<'_>]) -> Result<usize> {
        self.write(lists::first_filled(buffers))
    }

    final fn by_ref(&mut self) -> &mut Self
        ensures { result ≡ self }
    {
        self
    }

    /// Panics if `write` claims more bytes than it was given.
    #[partial]
    fn write_all(&mut self, bytes: &[u8]) -> Result<()>
        ensures { write_all_gives self.old bytes.now result self.new }
    {
        write_whole(self, bytes)
    }

    /// It panics if an impl returns an error that the writer didn't cause.
    /// A caller can ignore the last case of `panics_only_if`, which only restates `AsText`'s `failed` and never holds.
    #[inline]
    final fn write_fmt<'a, A: Drop>(&'a mut self, arguments: A) -> Result<()>
    where
        AsText<'a, Self>: Takes<A>,
        total_if {
            specs.ending.Ends (AsText-Takes.write_pieces-total_if this-call)
            × ((it : A) → A-Drop.drop-total_if this-call it)
        }
        panics_only_if {
            specs.ending.Panics (AsText-Takes.write_pieces-allows this-call)
            ⊎ ((it : A) × A-Drop.drop-allows this-call it panic)
            ⊎ (AsText-Takes.is_faithful arguments ≡ false)
            ⊎ ((it : _) × ¬ (AsText-Write-2.failed it ≡ Some (specs.fmt.is_stated it.error)))
        }
    {
        let mut out = AsText {
            inner: self,
            error: None,
        };
        match (fmt::write_fmt(&mut out, arguments), out.error) {
            (Ok(()), _) => Ok(()),
            (Err(_), Some(error)) => Err(error),
            (Err(_), None) => fmt::impl_failed(),
        }
    }
}

/// A writer of bytes as one of text. It keeps the error, since `fmt`'s has no room for it.
#[derive(Drop)]
pub struct AsText<'a, W> {
    inner: &'a mut W,
    error: Option<Error>,
}

impl<W: Write> fmt::Write for AsText<'_, W> {
    ghost failed = { λ it. Some (specs.fmt.is_stated it.error) };

    #[inline]
    fn write_str(&mut self, text: &str) -> fmt::Result {
        if let Err(error) = W::write_all(self.inner, text.as_bytes()) {
            self.error = Some(error);
            return Err(fmt::Error);
        }
        Ok(())
    }

    fn write_char(&mut self, character: char) -> fmt::Result {
        fmt::Write::write_str(self, character.encode_utf8(&mut [0; 4]))
    }

    fn string_for_fmt(&mut self) -> Option<&mut crate::string::String> {
        None
    }

    fn joins_pieces(&self) -> bool {
        false
    }
}

const NOT_WHOLE: &Message = &Message { kind: ErrorKind::WriteZero, text: "failed to write whole buffer" };

pub(crate) fn write_whole<W: Write>(writer: &mut W, mut bytes: &[u8]) -> Result<()>
    ensures { specs.streams.WritesAll W-Write.write_gives writer.old bytes.now result writer.new }
    total_if { specs.ending.WritesEnd W-Write.write_gives (W-Write.write-total_if this-call) }
    panics_only_if { specs.ending.WritesPanic W-Write.write_gives (W-Write.write-allows this-call) }
{
    write_from(writer, &mut bytes, NOT_WHOLE)
}

/// The slice becomes what wasn't written.
pub(super) fn write_from<W: Write>(
    writer: &mut W,
    rest: &mut &[u8],
    failure: &'static Message,
) -> Result<()>
    requires { failure.now.kind ≡ types.io-error_kind-ErrorKind.WriteZero }
    ensures { specs.streams.WritesUpTo W-Write.write_gives rest.new.now writer.old rest.old.now result writer.new }
    total_if { specs.ending.WritesEnd W-Write.write_gives (W-Write.write-total_if this-call) }
    panics_only_if { specs.ending.WritesPanic W-Write.write_gives (W-Write.write-allows this-call) }
{
    while rest.len() > 0 {
        let bytes = *rest;
        match writer.write(bytes) {
            Ok(0) => return Err(Error::with_message(failure)),
            Ok(count) if count <= bytes.len() => *rest = bytes.split_at(count).1,
            Ok(_) => abort(),
            Err(error) => error.unless_interrupted()?,
        }
    }
    Ok(())
}

/// For a writer that takes all that fits in one call.
#[inline]
pub(super) fn if_whole(written: usize, bytes: &[u8]) -> Result<()>
    ensures { specs.memory.Fit bytes.now written result }
{
    if written < bytes.len() {
        Err(Error::with_message(NOT_WHOLE))
    } else {
        Ok(())
    }
}

impl Write for Vec<u8> {
    ghost write_gives = { specs.memory.Appends };

    ghost flush_gives = { specs.memory.Stays };

    ghost write_all_gives = { specs.memory.AppendsAll };

    #[inline]
    fn write(&mut self, bytes: &[u8]) -> Result<usize> {
        Vec::extend_from_bytes(self, bytes);
        Ok(bytes.len())
    }

    #[inline]
    fn write_all(&mut self, bytes: &[u8]) -> Result<()> {
        Vec::extend_from_bytes(self, bytes);
        Ok(())
    }

    #[inline]
    fn flush(&mut self) -> Result<()> {
        Ok(())
    }

    fn write_vectored(&mut self, buffers: &[IoSlice<'_>]) -> Result<usize> {
        lists::write_each!(self, buffers)
    }
}

/// The slice becomes what is still unwritten.
impl Write for &mut [u8] {
    ghost write_gives = {
        λ before bytes result after.
          (result ≡ Ok (min (length bytes) (length before.old))) × specs.memory.UsesUp before bytes after
    };

    ghost flush_gives = { specs.memory.Stays };

    ghost write_all_gives = {
        λ before bytes result after.
          specs.memory.Fit bytes (length before.old) result × specs.memory.UsesUp before bytes after
    };

    #[inline]
    fn write(&mut self, bytes: &[u8]) -> Result<usize> {
        let room = mem::take(self);
        let count = copy_start(bytes, room);
        *self = room.get_mut(count..).unwrap();
        Ok(count)
    }

    #[inline]
    fn flush(&mut self) -> Result<()> {
        Ok(())
    }

    #[inline]
    fn write_all(&mut self, bytes: &[u8]) -> Result<()> {
        if_whole(self.write(bytes)?, bytes)
    }

    fn write_vectored(&mut self, buffers: &[IoSlice<'_>]) -> Result<usize> {
        lists::write_each!(self, buffers)
    }
}

impl Write for VecDeque<u8> {
    ghost write_gives = { specs.memory.Appends };

    ghost flush_gives = { specs.memory.Stays };

    ghost write_all_gives = { specs.memory.AppendsAll };

    fn write(&mut self, bytes: &[u8]) -> Result<usize> {
        self.extend_from_copies(bytes);
        Ok(bytes.len())
    }

    #[inline]
    fn flush(&mut self) -> Result<()> {
        Ok(())
    }

    #[inline]
    fn write_all(&mut self, bytes: &[u8]) -> Result<()> {
        self.write(bytes)?;
        Ok(())
    }

    fn write_vectored(&mut self, buffers: &[IoSlice<'_>]) -> Result<usize> {
        lists::write_each!(self, buffers)
    }
}

// ---- Pointers

pub trait DynWrite {
    #[unconfined]
    fn write(this: MutDyn<'_, Self>, bytes: &[u8]) -> Result<usize>;

    #[unconfined]
    fn flush(this: MutDyn<'_, Self>) -> Result<()>;

    #[unconfined]
    fn write_vectored(this: MutDyn<'_, Self>, buffers: &[IoSlice<'_>]) -> Result<usize>;

    #[unconfined]
    fn write_all(this: MutDyn<'_, Self>, bytes: &[u8]) -> Result<()>;
}

impl<W: Write> Write for &mut W {
    ghost write_gives = { specs.streams.TakesBehind W-Write.write_gives };

    ghost flush_gives = { specs.streams.GivesBehind W-Write.flush_gives };

    ghost write_all_gives = { specs.streams.TakesBehind W-Write.write_all_gives };

    fn write(&mut self, bytes: &[u8]) -> Result<usize> {
        W::write(&mut **self, bytes)
    }

    fn flush(&mut self) -> Result<()> {
        W::flush(&mut **self)
    }

    fn write_all(&mut self, bytes: &[u8]) -> Result<()> {
        W::write_all(&mut **self, bytes)
    }

    fn write_vectored(&mut self, buffers: &[IoSlice<'_>]) -> Result<usize> {
        W::write_vectored(&mut **self, buffers)
    }
}

impl<W: Write> Write for Box<W> {
    ghost write_gives = { W-Write.write_gives };

    ghost flush_gives = { W-Write.flush_gives };

    ghost write_all_gives = { W-Write.write_all_gives };

    fn write(&mut self, bytes: &[u8]) -> Result<usize> {
        W::write(&mut **self, bytes)
    }

    fn flush(&mut self) -> Result<()> {
        W::flush(&mut **self)
    }

    fn write_all(&mut self, bytes: &[u8]) -> Result<()> {
        W::write_all(&mut **self, bytes)
    }

    fn write_vectored(&mut self, buffers: &[IoSlice<'_>]) -> Result<usize> {
        W::write_vectored(&mut **self, buffers)
    }
}
