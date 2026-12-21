// Modified by Anthropic, 2026-12-14

//! Sequences of bytes, and the numbers and pointers in them. See `Bytes.antt`.

ghost { from RattleLemmas.Tests use IsTrue };

use crate::language::value::Provenance;
use crate::outcome::Fault;

/// A stored pointer's provenance travels with each of its bytes.
#[derive(Clone, Copy, PartialEq)]
#[total]
pub(crate) enum Byte {
    Uninit,
    Init(u8, Provenance),
}

impl Byte {
    pub(crate) fn new(number: u8) -> Byte {
        Byte::Init(number, Provenance::None)
    }

    pub(crate) fn number(self) -> Result<u8, Fault> {
        match self {
            Byte::Uninit => Err(Fault::Uninitialized),
            Byte::Init(number, _) => Ok(number),
        }
    }

    /// Whether it is part of a pointer to a function or a table.
    pub(crate) fn is_of_symbol(self) -> bool {
        matches!(self, Byte::Init(_, Provenance::Symbol(_)))
    }

    pub(crate) fn provenance(self) -> Provenance {
        match self {
            Byte::Uninit => Provenance::None,
            Byte::Init(_, provenance) => provenance,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
#[total]
pub(crate) struct Range {
    pub(crate) start: u64,
    pub(crate) size: u64,
}

impl Range {
    /// No block reaches the last address, so a range that saturates is inside none.
    pub(crate) fn end(self) -> u64
        ensures { result ≡ min (self.start + self.size) (2 ^ 64 - 1) }
    {
        self.start.saturating_add(self.size)
    }

    pub(crate) fn is_inside(self, outer: Range) -> bool
        ensures {
            IsTrue result
            → outer.start + outer.size < 2 ^ 64 - 1
            → (outer.start ≤ self.start) × (self.start + self.size ≤ outer.start + outer.size)
        }
    {
        outer.start <= self.start && self.end() <= outer.end()
    }

    /// An empty range overlaps nothing.
    pub(crate) fn overlaps(self, other: Range) -> bool {
        self.start.max(other.start) < self.end().min(other.end())
    }
}

/// A number's low `size` bytes, least significant first.
pub(crate) fn number_bytes(size: u64, number: u128, provenance: Provenance) -> Vec<Byte>
    ensures { length result ≡ size }
{
    let mut bytes = Vec::with_capacity(size as usize);
    let mut rest = number;
    for _ in 0..size {
        bytes.push(Byte::Init((rest % 256) as u8, provenance));
        rest /= 256;
    }
    bytes
}

/// Reading a number ignores provenance.
pub(crate) fn read_number(bytes: &[Byte]) -> Result<u128, Fault> {
    let mut number: u128 = 0;
    for byte in bytes.iter().rev() {
        number = number.wrapping_mul(256) | byte.number()? as u128;
    }
    Ok(number)
}

pub(crate) fn numbers(bytes: &[Byte]) -> Result<Vec<u8>, Fault> {
    let mut numbers = Vec::with_capacity(bytes.len());
    for byte in bytes {
        numbers.push(byte.number()?);
    }
    Ok(numbers)
}

/// A pointer has a provenance only if all its bytes agree on it.
pub(crate) fn read_provenance(bytes: &[Byte]) -> Provenance {
    let first = bytes
        .first()
        .map_or(Provenance::None, |byte| byte.provenance());
    if bytes.iter().all(|byte| byte.provenance() == first) {
        first
    } else {
        Provenance::None
    }
}

/// The bytes of a field or a tag, which a layout keeps inside its value.
pub(crate) fn part(bytes: &[Byte], offset: u64, size: u64) -> &[Byte]
    requires { offset + size ≤ length bytes.now }
    ensures { length result.now ≡ size }
{
    &bytes[offset as usize..(offset + size) as usize]
}

pub(crate) fn overwrite(bytes: &mut [Byte], offset: u64, new: &[Byte])
    requires { offset + length new.now ≤ length bytes.old }
    ensures { length bytes.new ≡ length bytes.old }
{
    let start = offset as usize;
    bytes[start..start + new.len()].copy_from_slice(new);
}

/// How many elements at the end of this array each have the same bytes as the one before.
pub(crate) fn count_repeats(bytes: &[Byte], length: u64) -> u64 {
    let size = element_size(bytes, length);
    if size == 0 {
        return length.saturating_sub(1);
    }

    let mut start = bytes.len();
    while start > size && bytes[start - 1] == bytes[start - 1 - size] {
        start -= 1;
    }
    ((bytes.len() - start) / size) as u64
}

/// The bytes are an array's, and only the first `written` elements are there. This repeats the last.
pub(crate) fn write_repeats(bytes: &mut [Byte], written: usize, repeats: u64)
    ensures { length bytes.new ≡ length bytes.old }
{
    let size = element_size(bytes, repeats.saturating_add(written as u64));
    for index in written.saturating_mul(size)..bytes.len() {
        bytes[index] = bytes[index.saturating_sub(size)];
    }
}

fn element_size(array: &[Byte], length: u64) -> usize {
    array.len().checked_div(length as usize).unwrap_or(0)
}
