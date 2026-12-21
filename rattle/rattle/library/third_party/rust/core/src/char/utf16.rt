// Modified by Anthropic, 2026-12-14

//! UTF-16, in which a character past U+FFFF is a high surrogate and then a low one.

use crate::marker::Model;

const HIGH: u16 = 0xd800;
const LOW: u16 = 0xdc00;

impl char {
    #[inline]
    pub const fn len_utf16(self) -> usize
        ensures { result ≡ cond (ltb self 0x1_0000) 1 2 }
    {
        if (self as u32) < 0x1_0000 { 1 } else { 2 }
    }

    /// It panics if the buffer is too short.
    pub fn encode_utf16(self, buffer: &mut [u16]) -> &mut [u16]
        ensures written { result.old ≡ specs.utf16.encode self }
        ensures rest { buffer.new ≡ result.new ++ drop (length result.old) buffer.old }
        panics_only_if { length buffer.old < length (specs.utf16.encode self) }
    {
        let written = buffer.get_mut(..self.len_utf16()).unwrap();
        match self.units() {
            (high, Some(low)) => written.copy_from_slice(&[high, low]),
            (only, None) => written.copy_from_slice(&[only]),
        }
        written
    }

    pub fn decode_utf16<I: IntoIterator<Item = u16>>(units: I) -> DecodeUtf16<I::IntoIter>
        ensures { (result.unread ≡ None) × I-IntoIterator.into_iter_gives units result.source }
    {
        decode_utf16(units)
    }

    pub(crate) fn units(self) -> (u16, Option<u16>)
        ensures { result.0 ∷ specs.iter.listed result.1 ≡ specs.utf16.encode self }
    {
        let code = self as u32;
        if code < 0x1_0000 {
            return (code as u16, None);
        }
        let offset = code - 0x1_0000;
        (HIGH + (offset / 0x400) as u16, Some(LOW + (offset % 0x400) as u16))
    }
}

pub fn decode_utf16<I: IntoIterator<Item = u16>>(units: I) -> DecodeUtf16<I::IntoIter>
    ensures { (result.unread ≡ None) × I-IntoIterator.into_iter_gives units result.source }
{
    DecodeUtf16 { unread: None, units: units.into_iter() }
}

#[derive(Clone, Drop)]
pub struct DecodeUtf16<I> {
    /// What followed a high surrogate, if it wasn't a low one.
    pub(crate) unread: Option<u16>,
    pub(crate) units: I,
}

impl<I> Model for DecodeUtf16<I> {
    ghost Value = { specs.utf16.Decoding I };
    ghost DecodeUtf16 = { λ unread units. record { unread = unread; source = units } };
}

impl<I: Iterator<Item = u16>> Iterator for DecodeUtf16<I> {
    type Item = Result<char, DecodeUtf16Error>;

    ghost next_gives = { specs.utf16.Decodes I-Iterator.next_gives };

    fn next(&mut self) -> Option<Result<char, DecodeUtf16Error>> {
        let first = self.next_unit()?;
        let unpaired = DecodeUtf16Error { code: first };
        if !is_high(first) {
            return Some(char::from_u32(first as u32).ok_or(unpaired));
        }

        let Some(second) = self.units.next() else {
            return Some(Err(unpaired));
        };
        if !is_low(second) {
            self.unread = Some(second);
            return Some(Err(unpaired));
        }
        let code = 0x1_0000 + (first - HIGH) as u32 * 0x400 + (second - LOW) as u32;
        Some(Ok(unsafe { char::from_u32_unchecked(code) }))
    }
}

impl<I: Iterator<Item = u16>> DecodeUtf16<I> {
    fn next_unit(&mut self) -> Option<u16>
        ensures next { specs.utf16.IsNext I-Iterator.next_gives self.old result self.new.source }
        ensures read { self.new.unread ≡ None }
    {
        match self.unread.take() {
            Some(unit) => Some(unit),
            None => self.units.next(),
        }
    }
}

#[inline]
fn is_high(unit: u16) -> bool
    ensures { result ≡ specs.utf16.is_high unit }
{
    unit / 0x400 == HIGH / 0x400
}

#[inline]
fn is_low(unit: u16) -> bool
    ensures { result ≡ specs.utf16.is_low unit }
{
    unit / 0x400 == LOW / 0x400
}

#[derive(Clone, Drop, PartialEq, Eq)]
pub struct DecodeUtf16Error {
    code: u16,
}

impl Model for DecodeUtf16Error {
    ghost Value = { ℕ };
    ghost DecodeUtf16Error = { λ code. code };
}

impl DecodeUtf16Error {
    pub fn unpaired_surrogate(&self) -> u16
        ensures { result ≡ self.now }
    {
        self.code
    }
}
