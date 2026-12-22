// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the recording compiler prints of each function, for `frames` to read.

#![targets("x86_64-linux")]
#![dialect(Rust)]

use base::Name;
use encoding::{DecodeError, Decoder, Encode, Encoder};

/// Each record starts with this, so a build's other output may lie between them.
const MARK: &[u8] = b"\0rattle frames\0";

pub struct Record {
    pub code: Fingerprint,
    /// The function's own comes first, and each caller before its callees.
    pub frames: Vec<Frame>,
    /// Its instructions, from its first byte on.
    pub runs: Vec<Run>,
}

pub struct Frame {
    pub function: Name,
    pub caller: u32,
}

#[derive(Clone, Copy)]
pub struct Run {
    pub length: u32,
    /// The innermost.
    pub frame: u32,
}

/// Recognizes a function's code in an executable.
pub struct Fingerprint {
    length: u32,
    /// The start and end of each range that the linker writes.
    holes: Vec<(u32, u32)>,
    checksum: u64,
}

impl Fingerprint {
    pub fn of(code: &object::Code) -> Fingerprint {
        let holes: Vec<(u32, u32)> = code
            .relocations()
            .iter()
            .map(|it| (it.offset(), it.end() as u32))
            .collect();
        Fingerprint {
            length: code.bytes().len() as u32,
            checksum: checksum(code.bytes(), &holes),
            holes,
        }
    }

    pub fn is_at_start_of(&self, bytes: &[u8]) -> bool {
        let length = self.length as usize;
        length <= bytes.len() && checksum(&bytes[..length], &self.holes) == self.checksum
    }
}

fn checksum(code: &[u8], holes: &[(u32, u32)]) -> u64 {
    let mut bytes = code.to_vec();
    for (start, end) in holes {
        bytes[*start as usize..*end as usize].fill(0);
    }
    u64::from_le_bytes(encoding::checksum_of(&bytes))
}

impl Record {
    pub fn to_bytes(&self) -> Vec<u8> {
        let encoded = encoding::to_bytes(self);
        let mut bytes = MARK.to_vec();
        bytes.extend_from_slice(&(encoded.len() as u32).to_le_bytes());
        bytes.extend_from_slice(&encoded);
        bytes
    }

    /// `None` if one is damaged.
    pub fn all_in(mut output: &[u8]) -> Option<Vec<Record>> {
        let mut records = Vec::new();
        while !output.is_empty() {
            if !output.starts_with(MARK) {
                output = &output[1..];
                continue;
            }
            let (length, rest) = output[MARK.len()..].split_first_chunk::<4>()?;
            let (encoded, rest) = rest.split_at_checked(u32::from_le_bytes(*length) as usize)?;
            records.push(encoding::from_bytes(encoded).ok()?);
            output = rest;
        }
        Some(records)
    }
}

impl Encode for Record {
    fn encode(&self, out: &mut Encoder) {
        (self.code.length, self.code.checksum).encode(out);
        out.write_list(&self.code.holes);
        out.write_list(&self.frames);
        out.write_list(&self.runs);
    }

    fn decode(input: &mut Decoder<'_>) -> Result<Record, DecodeError> {
        let (length, checksum) = <(u32, u64)>::decode(input)?;
        let code = Fingerprint {
            length,
            checksum,
            holes: input.read_list()?,
        };
        Ok(Record {
            code,
            frames: input.read_list()?,
            runs: input.read_list()?,
        })
    }
}

impl Encode for Frame {
    fn encode(&self, out: &mut Encoder) {
        self.function.encode(out);
        self.caller.encode(out);
    }

    fn decode(input: &mut Decoder<'_>) -> Result<Frame, DecodeError> {
        Ok(Frame {
            function: Name::decode(input)?,
            caller: u32::decode(input)?,
        })
    }
}

impl Encode for Run {
    fn encode(&self, out: &mut Encoder) {
        (self.length, self.frame).encode(out);
    }

    fn decode(input: &mut Decoder<'_>) -> Result<Run, DecodeError> {
        Ok(Run {
            length: u32::decode(input)?,
            frame: u32::decode(input)?,
        })
    }
}
