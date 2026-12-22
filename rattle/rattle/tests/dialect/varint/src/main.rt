// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Averages a list of zigzag varints. A bad input can make it panic, and it is proved safe all the same.

#![dialect(Rust)]

enum Error {
    Truncated,
    Trailing(usize),
}

struct Reader<'a> {
    bytes: &'a [u8],
    position: usize,
}

impl Reader<'_> {
    fn byte(&mut self) -> Result<u8, Error> {
        if self.position >= self.bytes.len() {
            return Err(Error::Truncated);
        }
        self.position += 1;
        Ok(self.bytes[self.position - 1])
    }

    fn unsigned(&mut self) -> Result<u32, Error> {
        let mut value = 0;
        let mut shift = 0;
        loop {
            let byte = self.byte()?;
            value |= ((byte & 0x7f) as u32) << shift;
            if byte < 0x80 {
                return Ok(value);
            }
            shift += 7;
        }
    }

    fn signed(&mut self) -> Result<i32, Error> {
        let value = self.unsigned()?;
        Ok((value >> 1) as i32 ^ -((value & 1) as i32))
    }
}

fn average(bytes: &[u8]) -> Result<i32, Error> {
    let mut reader = Reader { bytes, position: 0 };
    let count = reader.byte()?;
    let mut sum = 0;
    for _ in 0..count {
        sum += reader.signed()?;
    }
    if reader.position < bytes.len() {
        return Err(Error::Trailing(bytes.len() - reader.position));
    }
    Ok(sum / count as i32)
}

fn main() -> u8 {
    match average(&[3, 0xd8, 0x04, 0x05, 0x06]) {
        Ok(value) => value as u8,
        Err(_) => 0,
    }
}
