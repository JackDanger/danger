// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! RFC 1951, 3.2.2: a prefix code, given by the lengths of its symbols' codes.
//! The length 0 says that the symbol has no code.

use crate::bits::{Bits, msb};
use core::marker::Model;

ghost { use Rattle.format.specs.Huffman as twin };
ghost { from Rattle.format.specs.Huffman use Fits };
ghost { from Rattle.format.specs.Parser use ◌leaving◌ };
ghost { from native.List use get_or };

/// How many symbols have the length `n`
fn count(lengths: &[usize], n: usize) -> usize
    ensures { result ≡ twin.count lengths.now n }
{
    let mut count = 0;
    for &len in lengths {
        if len == n {
            count += 1;
        }
    }
    count
}

/// Step 1: how many codes have each length
fn bl_count(lengths: &[usize], len: usize) -> usize
    ensures { result ≡ twin.bl_count lengths.now len }
{
    if len == 0 { 0 } else { count(lengths, len) }
}

/// Step 2: the least code of each length
fn next_code(lengths: &[usize], len: usize) -> usize
    requires { Fits lengths.now × len ≤ 15 }
    ensures { result ≡ twin.next_code lengths.now len }
{
    let mut code = 0;
    for shorter in 0..len {
        code = (code + bl_count(lengths, shorter)) * 2;
    }
    code
}

/// Step 3: the symbols of one length have consecutive codes
fn code_of(lengths: &[usize], v: usize) -> usize
    requires { Fits lengths.now × v < length lengths.now }
    ensures { result ≡ twin.code_of lengths.now v }
{
    next_code(lengths, lengths[v]) + count(&lengths[..v], lengths[v])
}

/// The code as it stands in the stream
fn word(lengths: &[usize], v: usize) -> Vec<usize>
    requires { Fits lengths.now × v < length lengths.now }
    ensures { result ≡ twin.word lengths.now v }
{
    msb(lengths[v], code_of(lengths, v))
}

/// The lengths, with each symbol's word worked out once
#[derive(Drop)]
pub struct Code {
    lengths: Vec<usize>,
    words: Vec<Vec<usize>>,
    ghost each: { length words ≡ length lengths },
    ghost agree: { (v : ℕ) → v < length lengths → get_or words v [] ≡ twin.word lengths v },
}

impl Model for Code {
    ghost Value = { List ℕ };
    ghost Code = { λ lengths words. lengths };
}

impl Code {
    pub fn new(lengths: &[usize]) -> Code
        requires { Fits lengths.now }
        ensures { result ≡ lengths.now }
    {
        let mut words = Vec::new();
        for v in 0..lengths.len() {
            words.push(word(lengths, v));
        }
        Code {
            lengths: lengths.to_vec(),
            words,
        }
    }

    /// The symbol whose word comes next
    pub fn symbol(&self, input: &mut Bits) -> Option<usize>
        ensures { result leaving input.new ≡ twin.symbol self.now input.old }
    {
        for v in 0..self.lengths.len() {
            let mut rest = *input;
            if self.lengths[v] != 0 && rest.expect(&self.words[v]).is_some() {
                *input = rest;
                return Some(v);
            }
        }
        None
    }
}

/// Kraft's sum, times 2^15: a code of `len` bits begins 2^(15 - len) of the strings of 15 bits.
fn used(lengths: &[usize]) -> usize
    requires { Fits lengths.now }
    ensures { result ≡ twin.used lengths.now }
{
    let mut used = 0;
    for &len in lengths {
        if len != 0 {
            used += (1 << 15) >> len;
        }
    }
    used
}

pub fn is_complete(lengths: &[usize]) -> bool
    requires { Fits lengths.now }
    ensures { result ≡ twin.is_complete lengths.now }
{
    used(lengths) == 1 << 15
}

/// One code, of one bit
pub fn is_lone(lengths: &[usize]) -> bool
    requires { Fits lengths.now }
    ensures { result ≡ twin.is_lone lengths.now }
{
    used(lengths) == 1 << 14 && count(lengths, 1) == 1
}

pub fn is_empty(lengths: &[usize]) -> bool
    requires { Fits lengths.now }
    ensures { result ≡ twin.is_empty lengths.now }
{
    used(lengths) == 0
}
