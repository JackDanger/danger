// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Total code that formats by other traits than `Display`.

#![total]

use std::fmt::{self, Debug, Display, Formatter};
use std::io::{self, Write as _};

pub fn radixes(address: u64, offset: i32, bits: &u8) -> String {
    format!("{address:016x} {offset:X} {bits:#b} {bits:o}")
}

pub fn values(name: &str, mark: char, count: Option<u8>, items: &Vec<i32>, ratio: f64) -> String {
    format!("{name:?} {mark:?} {count:#?} {items:x?} {ratio} {ratio:?} {ratio:e}")
}

pub fn to_bytes(out: &mut Vec<u8>, outcome: &Result<bool, String>) -> io::Result<()> {
    write!(out, "{outcome:?} {:02x}", 7u8)
}

pub fn in_hex(byte: u8) -> String
    ensures { result ≡ specs.writing.in_bits false 4 byte }
{
    format!("{byte:x}")
}

pub fn nothing() -> String
    ensures { result ≡ [ 78, 111, 110, 101 ] }
{
    let none: Option<u8> = None;
    format!("{none:?}")
}

#[derive(Drop)]
pub struct Name {
    pub text: String,
}

impl Debug for Name {
    ghost fmt_gives = { specs.debug.Gives λ (it : Self). specs.debug.text it.text };
    ghost shows = { specs.debug.stated λ (it : Self). specs.debug.text it.text };

    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        Debug::fmt(&self.text.as_str(), f)
    }
}

#[derive(Clone, Copy)]
pub struct Id {
    pub index: u32,
}

impl Debug for Id {
    ghost fmt_gives = { specs.debug.Gives specs.debug.anything };
    ghost shows = { specs.debug.stated specs.debug.anything };

    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.debug_struct("Id").field("index", &self.index).finish()
    }
}

impl Display for Id {
    ghost shows = { λ _. Some λ _. ⊤ };

    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "#{:x}", self.index)
    }
}

pub fn named(name: &Name, ids: &[Id], id: Id) -> String {
    format!("{name:?}: {ids:?} {id}")
}
