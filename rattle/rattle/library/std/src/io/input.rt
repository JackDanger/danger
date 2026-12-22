// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use crate::fmt::{self, Debug, Formatter};
use crate::io::{
    self, BAD_DESCRIPTOR, BufRead, BufReader, Errno, Error, IoSliceMut, Lines, Read, Result,
    STANDARD_INPUT,
};
use crate::string::String;
use crate::sync::{Mutex, MutexGuard};
use crate::vec::Vec;

/// It is `None` until the first read.
static STDIN: Mutex<Option<BufReader<Unbuffered>>> = Mutex::new(None);

/// Standard input. Every handle shares one buffer, which each call locks.
#[derive(Drop)]
pub struct Stdin(());

pub fn stdin() -> Stdin {
    Stdin(())
}

impl Stdin {
    #[partial]
    #[never_panics]
    pub fn lock(&self) -> StdinLock<'static> {
        StdinLock(STDIN.lock())
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn read_line(&self, text: &mut String) -> Result<usize> {
        self.lock().read_line(text)
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn lines(self) -> Lines<StdinLock<'static>> {
        self.lock().lines()
    }
}

impl Read for Stdin {
    ghost read_gives = { λ _ old _ result _. specs.streams.AtMost old result };

    ghost read_to_end_gives = { specs.streams.AppendsRest };

    ghost read_to_string_gives = { specs.streams.AsText specs.streams.AppendsRest };

    #[partial]
    #[never_panics]
    #[unconfined]
    fn read(&mut self, buffer: &mut [u8]) -> Result<usize> {
        self.lock().read(buffer)
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    fn read_to_end(&mut self, bytes: &mut Vec<u8>) -> Result<usize> {
        self.lock().read_to_end(bytes)
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    fn read_to_string(&mut self, text: &mut String) -> Result<usize> {
        self.lock().read_to_string(text)
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    fn read_exact(&mut self, buffer: &mut [u8]) -> Result<()> {
        self.lock().read_exact(buffer)
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    fn read_vectored(&mut self, buffers: &mut [IoSliceMut<'_>]) -> Result<usize> {
        self.lock().read_vectored(buffers)
    }
}

#[derive(Drop)]
pub struct StdinLock<'a>(MutexGuard<'a, Option<BufReader<Unbuffered>>>);

impl StdinLock<'_> {
    #[partial]
    #[never_panics]
    #[unconfined]
    fn reader(&mut self) -> &mut BufReader<Unbuffered> {
        let reader = &mut *self.0;
        if reader.is_none() {
            *reader = Some(BufReader::new(Unbuffered));
        }
        reader.as_mut().unwrap()
    }
}

impl Read for StdinLock<'_> {
    ghost read_gives = { λ _ old _ result _. specs.streams.AtMost old result };

    ghost read_to_end_gives = { specs.streams.AppendsRest };

    ghost read_to_string_gives = { specs.streams.AsText specs.streams.AppendsRest };

    #[partial]
    #[never_panics]
    #[unconfined]
    fn read(&mut self, buffer: &mut [u8]) -> Result<usize> {
        self.reader().read(buffer)
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    fn read_to_end(&mut self, bytes: &mut Vec<u8>) -> Result<usize> {
        self.reader().read_to_end(bytes)
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    fn read_to_string(&mut self, text: &mut String) -> Result<usize> {
        let mut bytes = Vec::new();
        let answer = self.read_to_end(&mut bytes);
        io::append_text(text, bytes.as_slice(), answer)
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    fn read_exact(&mut self, buffer: &mut [u8]) -> Result<()> {
        io::fill_by_reading(self, buffer)
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    fn read_vectored(&mut self, buffers: &mut [IoSliceMut<'_>]) -> Result<usize> {
        self.reader().read_vectored(buffers)
    }
}

impl BufRead for StdinLock<'_> {
    #[partial]
    #[never_panics]
    #[unconfined]
    fn fill_buf(&mut self) -> Result<&[u8]> {
        self.reader().fill_buf()
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    fn consume(&mut self, count: usize) {
        self.reader().consume(count)
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    fn read_until(&mut self, delimiter: u8, bytes: &mut Vec<u8>) -> Result<usize> {
        self.reader().read_until(delimiter, bytes)
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    fn read_line(&mut self, text: &mut String) -> Result<usize> {
        self.reader().read_line(text)
    }

    #[partial]
    #[unconfined]
    fn skip_until(&mut self, delimiter: u8) -> Result<usize> {
        self.reader().skip_until(delimiter)
    }
}

#[derive(Clone, Copy)]
struct Unbuffered;

impl Read for Unbuffered {
    ghost read_gives = { λ _ old _ result _. specs.streams.AtMost old result };

    ghost read_to_end_gives = { specs.streams.AppendsRest };

    #[partial]
    #[never_panics]
    #[unconfined]
    fn read(&mut self, buffer: &mut [u8]) -> Result<usize> {
        or_at_end(io::read(STANDARD_INPUT, buffer))
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    fn read_to_end(&mut self, bytes: &mut Vec<u8>) -> Result<usize> {
        let start = bytes.len();
        match io::read_to_end(STANDARD_INPUT, bytes) {
            Err(Errno(BAD_DESCRIPTOR)) => Ok(bytes.len() - start),
            answer => io::described(answer),
        }
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    fn read_vectored(&mut self, buffers: &mut [IoSliceMut<'_>]) -> Result<usize> {
        or_at_end(io::read_vectored(STANDARD_INPUT, buffers))
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    fn read_exact(&mut self, buffer: &mut [u8]) -> Result<()> {
        io::fill_by_reading(self, buffer)
    }
}

/// A closed stream is at its end.
fn or_at_end(answer: core::result::Result<usize, Errno>) -> Result<usize>
    ensures { (count : ℕ) → result ≡ Ok count → (answer ≡ Ok count) ⊎ (count ≡ 0) }
{
    match answer {
        Ok(count) => Ok(count),
        Err(Errno(BAD_DESCRIPTOR)) => Ok(0),
        Err(errno) => Err(Error::from(errno)),
    }
}

impl Debug for Stdin {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.write_str("Stdin { .. }")
    }
}

impl Debug for StdinLock<'_> {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.write_str("StdinLock { .. }")
    }
}
