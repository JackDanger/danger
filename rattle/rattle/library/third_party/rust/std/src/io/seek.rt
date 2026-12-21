// Modified by Anthropic, 2026-12-14

use crate::boxed::Box;
use crate::fmt::Debug;
use crate::io::adapters::widen;
use crate::io::{ErrorKind, Result};
use crate::object::MutDyn;
use crate::os::fd::checked;
use crate::os::linux;

const SEEK_SET: u32 = 0;

const SEEK_CUR: u32 = 1;

const SEEK_END: u32 = 2;

/// A position in a stream.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SeekFrom {
    Start(u64),
    End(i64),
    Current(i64),
}

#[default_in_dyn]
pub trait Seek {
    ghost seek_gives: { specs.seeking.Seeking Self } = { λ _ _ _ _. ⊤ };

    ghost rewind_gives: { specs.streams.Giving Self ⊤ } = { λ _ _ _. ⊤ };

    ghost stream_position_gives: { specs.streams.Giving Self ℕ } = { λ _ _ _. ⊤ };

    ghost seek_relative_gives: { Self → ℤ → specs.streams.Done → Self → Type 0 } = { λ _ _ _ _. ⊤ };

    /// Returns the new position, counted from the start.
    fn seek(&mut self, position: SeekFrom) -> Result<u64>
        ensures { seek_gives self.old position result self.new };

    fn rewind(&mut self) -> Result<()>
        ensures { rewind_gives self.old result self.new }
    {
        self.seek(SeekFrom::Start(0))?;
        Ok(())
    }

    fn stream_position(&mut self) -> Result<u64>
        ensures { stream_position_gives self.old result self.new }
    {
        self.seek(SeekFrom::Current(0))
    }

    fn seek_relative(&mut self, offset: i64) -> Result<()>
        ensures { seek_relative_gives self.old offset result self.new }
    {
        self.seek(SeekFrom::Current(offset))?;
        Ok(())
    }
}

#[partial]
#[never_panics]
#[unconfined]
pub(crate) fn seek_descriptor(file: u32, position: SeekFrom) -> Result<u64> {
    let (offset, origin) = match position {
        SeekFrom::Start(offset) => (offset.cast_signed(), SEEK_SET),
        SeekFrom::End(offset) => (offset, SEEK_END),
        SeekFrom::Current(offset) => (offset, SEEK_CUR),
    };
    let Ok(offset) = isize::try_from(offset) else {
        return Err(ErrorKind::InvalidInput.into())
    };
    Ok(widen(checked(linux::lseek(file, offset.cast_unsigned(), origin))?))
}

// ---- Pointers

pub trait DynSeek {
    #[unconfined]
    fn seek(this: MutDyn<'_, Self>, position: SeekFrom) -> Result<u64>;

    #[unconfined]
    fn rewind(this: MutDyn<'_, Self>) -> Result<()>;

    #[unconfined]
    fn stream_position(this: MutDyn<'_, Self>) -> Result<u64>;

    #[unconfined]
    fn seek_relative(this: MutDyn<'_, Self>, offset: i64) -> Result<()>;
}

impl<S: Seek> Seek for &mut S {
    ghost seek_gives = { specs.streams.TakesBehind S-Seek.seek_gives };

    ghost rewind_gives = { specs.streams.GivesBehind S-Seek.rewind_gives };

    ghost stream_position_gives = { specs.streams.GivesBehind S-Seek.stream_position_gives };

    ghost seek_relative_gives = { specs.streams.TakesBehind S-Seek.seek_relative_gives };

    fn seek(&mut self, position: SeekFrom) -> Result<u64> {
        S::seek(&mut **self, position)
    }

    fn rewind(&mut self) -> Result<()> {
        S::rewind(&mut **self)
    }

    fn stream_position(&mut self) -> Result<u64> {
        S::stream_position(&mut **self)
    }

    fn seek_relative(&mut self, offset: i64) -> Result<()> {
        S::seek_relative(&mut **self, offset)
    }
}

impl<S: Seek> Seek for Box<S> {
    ghost seek_gives = { S-Seek.seek_gives };

    ghost rewind_gives = { S-Seek.rewind_gives };

    ghost stream_position_gives = { S-Seek.stream_position_gives };

    ghost seek_relative_gives = { S-Seek.seek_relative_gives };

    fn seek(&mut self, position: SeekFrom) -> Result<u64> {
        S::seek(&mut **self, position)
    }

    fn rewind(&mut self) -> Result<()> {
        S::rewind(&mut **self)
    }

    fn stream_position(&mut self) -> Result<u64> {
        S::stream_position(&mut **self)
    }

    fn seek_relative(&mut self, offset: i64) -> Result<()> {
        S::seek_relative(&mut **self, offset)
    }
}
