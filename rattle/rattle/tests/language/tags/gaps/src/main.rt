// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Casts and comparisons of enums whose discriminants have gaps, at the edges of each size of tag.

use std::mem::size_of;
use std::process::ExitCode;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Byte {
    A = 0,
    B = 255,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum PastByte {
    A = 0,
    B = 256,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Short {
    A = 0,
    B = 65535,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum PastShort {
    A = 0,
    B = 65536,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum SignedByte {
    A = -128,
    B = 127,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum AboveSignedByte {
    A = -1,
    B = 128,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum BelowSignedByte {
    A = -129,
    B = 0,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum SignedShort {
    A = -32768,
    B = 32767,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum BelowSignedShort {
    A = -32769,
    B = 0,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Word {
    A = -2147483648,
    B = 2147483647,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum PastWord {
    A = 0,
    B = 2147483648,
}

#[derive(Clone, Copy, PartialEq, Eq)]
#[repr(isize)]
enum Native {
    A = -5,
    B = 5,
}

#[derive(Clone, Copy, PartialEq, Eq)]
#[repr(u64)]
enum Long {
    A = 1,
    B = 0x7fff_ffff_ffff_ffff,
}

#[derive(Clone, Copy, PartialEq, Eq)]
#[repr(u64)]
enum Longest {
    A = 1,
    B = 0x8000_0000_0000_0001,
}

#[derive(Clone, Copy, PartialEq, Eq)]
#[repr(i64)]
enum SignedLong {
    A = -0x8000_0000_0000_0000,
    B = 7,
}

#[derive(Clone, Copy, PartialEq, Eq)]
#[repr(u32)]
enum Roomy {
    A = 9,
    B = 3,
    C = 300,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Lone {
    A = 77,
}

/// Only a cast or a pattern uses it up.
#[derive(PartialEq)]
enum Ticket {
    Single = 10,
    Return = 20,
}

#[derive(Drop, PartialEq)]
enum Uncopied {
    A = 3,
    B = 30,
}

const FROM_CONSTANT: Roomy = Roomy::C;

const IN_CONSTANT: u32 = FROM_CONSTANT as u32;

#[total]
fn wider(it: SignedByte) -> i64
    ensures { (result +ℤ pos 128 ≡ pos 0) ⊎ (result ≡ pos 127) }
{
    it as i64
}

#[total]
fn narrower(it: Roomy) -> u16
    ensures { result ≤ 300 }
{
    it as u16
}

#[total]
fn narrower_than_a_word(it: PastByte) -> u16
    ensures { result ≤ 256 }
{
    it as u16
}

#[total]
fn price(ticket: Ticket) -> u8
    ensures { 10 ≤ result }
{
    ticket as u8
}

fn differ() -> bool
    ensures { result ≡ false }
{
    Roomy::A == Roomy::B
}

macro_rules! holds {
    ($name:ident, $size:expr, $int:ty, $a:expr, $b:expr) => {{
        let (a, b) = ($name::A, $name::B);
        size_of::<$name>() == $size
            && a as $int == $a
            && b as $int == $b
            && a == a
            && b == b
            && a != b
    }};
}

fn byte() -> bool {
    holds!(Byte, 1, i64, 0, 255)
}

fn past_byte() -> bool {
    holds!(PastByte, 2, i64, 0, 256)
}

fn short() -> bool {
    holds!(Short, 2, i64, 0, 65535)
}

fn past_short() -> bool {
    holds!(PastShort, 4, i64, 0, 65536)
}

fn signed_byte() -> bool {
    holds!(SignedByte, 1, i64, -128, 127)
}

fn above_signed_byte() -> bool {
    holds!(AboveSignedByte, 2, i64, -1, 128)
}

fn below_signed_byte() -> bool {
    holds!(BelowSignedByte, 2, i64, -129, 0)
}

fn signed_short() -> bool {
    holds!(SignedShort, 2, i64, -32768, 32767)
}

fn below_signed_short() -> bool {
    holds!(BelowSignedShort, 4, i64, -32769, 0)
}

fn word() -> bool {
    holds!(Word, 4, i64, -2147483648, 2147483647)
}

fn past_word() -> bool {
    holds!(PastWord, 4, i64, 0, 2147483648)
}

fn native() -> bool {
    holds!(Native, 8, i64, -5, 5)
}

fn long() -> bool {
    holds!(Long, 8, u64, 1, 0x7fff_ffff_ffff_ffff)
}

fn longest() -> bool {
    holds!(Longest, 8, u64, 1, 0x8000_0000_0000_0001)
}

fn signed_long() -> bool {
    holds!(SignedLong, 8, i64, i64::MIN, 7)
}

fn same_price(one: Ticket, other: Ticket) -> bool {
    let is_same = one == other;
    is_same == (price(one) == price(other))
}

fn others() -> bool {
    let lone = Lone::A;
    wider(SignedByte::A) == -128
        && narrower(Roomy::C) == 300
        && narrower_than_a_word(PastByte::B) == 256
        && price(Ticket::Single) == 10
        && price(Ticket::Return) == 20
        && same_price(Ticket::Single, Ticket::Return)
        && same_price(Ticket::Return, Ticket::Return)
        && !differ()
        && lone as u8 == 77
        && lone == lone
        && Uncopied::A != Uncopied::B
        && IN_CONSTANT == 300
}

fn main() -> ExitCode {
    let unsigned = byte() && past_byte() && short() && past_short() && past_word() && long();
    let signed = signed_byte() && above_signed_byte() && below_signed_byte() && native();
    let larger = signed_short() && below_signed_short() && word() && signed_long() && longest();
    ExitCode::from(if unsigned && signed && larger && others() {
        42
    } else {
        1
    })
}
