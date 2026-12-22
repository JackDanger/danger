// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Little-endian numbers, and strings that end in a zero.

pub fn number_at(bytes: &[u8], at: usize, size: usize) -> Option<usize> {
    let field = slice(bytes, at, size)?;
    Some(
        field
            .iter()
            .rev()
            .fold(0, |number, byte| number << 8 | *byte as usize),
    )
}

pub fn slice(bytes: &[u8], at: usize, size: usize) -> Option<&[u8]> {
    bytes.get(at..at.checked_add(size)?)
}

pub fn string_at(bytes: &[u8], at: usize) -> Option<&str> {
    let rest = bytes.get(at..)?;
    let length = rest.iter().position(|byte| *byte == 0)?;
    std::str::from_utf8(&rest[..length]).ok()
}

#[derive(Default)]
pub struct Out {
    pub bytes: Vec<u8>,
}

impl Out {
    pub fn copy_of(bytes: &[u8]) -> Out {
        Out {
            bytes: bytes.to_vec(),
        }
    }

    pub fn len(&self) -> usize {
        self.bytes.len()
    }

    pub fn raw(&mut self, bytes: &[u8]) {
        self.bytes.extend_from_slice(bytes);
    }

    pub fn number(&mut self, size: usize, number: usize) {
        self.raw(&number.to_le_bytes()[..size]);
    }

    pub fn set(&mut self, at: usize, size: usize, number: usize) {
        self.bytes[at..at + size].copy_from_slice(&number.to_le_bytes()[..size]);
    }

    /// As an unsigned LEB128.
    pub fn varying(&mut self, mut number: usize) {
        while number >= 0x80 {
            self.bytes.push((number % 0x80 + 0x80) as u8);
            number /= 0x80;
        }
        self.bytes.push(number as u8);
    }

    /// Gives where it starts.
    pub fn string(&mut self, text: &str) -> usize {
        let start = self.len();
        self.raw(text.as_bytes());
        self.bytes.push(0);
        start
    }
}
