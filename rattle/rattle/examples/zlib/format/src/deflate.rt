// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! RFC 1951: what a deflate stream decodes to.
//!
//! It follows zlib where that differs from the RFC.
//!
//! Stricter than the RFC:
//!   - It refuses over 30 distance codes, where the RFC allows 32.
//!
//! Looser:
//!   - It accepts the symbol 284 with the extra bits 31, as the length 258.
//!   - It accepts a literal/length code that is one code of one bit. The RFC allows that only for distances.
//!
//! Where the RFC is silent:
//!   - It refuses any other incomplete or oversubscribed code, but for an empty distance code.
//!   - It refuses a header that gives the end of the block no code.
//!   - It refuses a repeat with no previous length, and a run that passes the last length.
//!   - It refuses bits that are no code's word.
//!   - It ignores the bits that fill the last byte, or the byte before a stored block's length.

use crate::bits::{Bits, bits};
use crate::huffman::{Code, is_complete, is_empty, is_lone};
use crate::parser::require;
use crate::tables::{
    DISTANCE_BASES, DISTANCE_EXTRAS, LENGTH_BASES, LENGTH_CODE_ORDER, LENGTH_EXTRAS,
};

ghost { use Rattle.format.specs.Deflate as twin };
ghost { from Rattle.format.specs.Parser use ◌leaving◌ };

// ---- The stream (3.2.3)

/// It takes each byte of which it read a bit.
pub fn inflate(bytes: &mut &[u8]) -> Option<Vec<u8>>
    ensures { result leaving bytes.new.now ≡ twin.inflate bytes.old.now }
{
    let mut input = bits(*bytes);
    let out = blocks(&mut input)?;
    *bytes = input.whole_bytes();
    Some(out)
}

fn blocks(input: &mut Bits) -> Option<Vec<u8>>
    ensures { result leaving input.new ≡ twin.blocks input.old }
{
    let mut out = Vec::new();
    loop {
        let bfinal = input.number(1)?;
        let btype = input.number(2)?;
        out = block(btype, out, input)?;
        if bfinal == 1 {
            return Some(out);
        }
    }
}

/// It gets the output so far, and gives it with the block's bytes added.
fn block(btype: usize, out: Vec<u8>, input: &mut Bits) -> Option<Vec<u8>>
    ensures { result leaving input.new ≡ twin.block btype out input.old }
{
    match btype {
        0 => stored(out, input),
        1 => symbols(&fixed_lengths(), &fixed_distances(), out, input),
        2 => {
            let (literals, distances) = header(input)?;
            symbols(&literals, &distances, out, input)
        }
        _ => None,
    }
}

// ---- A stored block (3.2.4)

fn stored(mut out: Vec<u8>, input: &mut Bits) -> Option<Vec<u8>>
    ensures { result leaving input.new ≡ twin.stored out input.old }
{
    *input = bits(input.whole_bytes());
    let len = input.number(16)?;
    let nlen = input.number(16)?;
    require(len + nlen == 0xFFFF)?;
    for _ in 0..len {
        out.push(input.number(8)? as u8);
    }
    Some(out)
}

// ---- Compressed data (3.2.3, 3.2.5)

fn symbols(literals: &Code, distances: &Code, mut out: Vec<u8>, input: &mut Bits) -> Option<Vec<u8>>
    ensures { result leaving input.new ≡ twin.symbols literals.now distances.now out input.old }
{
    loop {
        let s = literals.symbol(input)?;
        if s < 256 {
            out.push(s as u8);
        } else if s == 256 {
            return Some(out);
        } else {
            let len = match_length(s, input)?;
            let distance = match_distance(distances.symbol(input)?, input)?;
            require(distance <= out.len())?;
            copy_back(len, distance, &mut out);
        }
    }
}

/// Extra bits come lowest first, as 3.1.1 and erratum 7764 say, against the text of 3.2.5.
fn match_length(s: usize, input: &mut Bits) -> Option<usize>
    requires { 257 ≤ s }
    ensures { result leaving input.new ≡ twin.match_length s input.old }
{
    require(s <= 285)?;
    let extra = input.number(LENGTH_EXTRAS[s - 257])?;
    Some(LENGTH_BASES[s - 257] + extra)
}

fn match_distance(s: usize, input: &mut Bits) -> Option<usize>
    ensures { result leaving input.new ≡ twin.match_distance s input.old }
{
    require(s <= 29)?;
    let extra = input.number(DISTANCE_EXTRAS[s])?;
    Some(DISTANCE_BASES[s] + extra)
}

/// One byte at a time, so that a match may reach into itself
fn copy_back(len: usize, distance: usize, out: &mut Vec<u8>)
    requires { 1 ≤ distance × distance ≤ length out.old }
    ensures { out.new ≡ twin.copy_back len distance out.old }
{
    for _ in 0..len {
        out.push(out[out.len() - distance]);
    }
}

// ---- The fixed codes (3.2.6)

fn fixed_lengths() -> Code
    ensures { result ≡ twin.fixed_lengths }
{
    let mut lengths = Vec::new();
    lengths.extend_from_slice(&[8; 144]);
    lengths.extend_from_slice(&[9; 112]);
    lengths.extend_from_slice(&[7; 24]);
    lengths.extend_from_slice(&[8; 8]);
    Code::new(&lengths)
}

fn fixed_distances() -> Code
    ensures { result ≡ twin.fixed_distances }
{
    Code::new(&[5; 32])
}

// ---- Dynamic codes (3.2.7)

/// The literal/length code and the distance code
fn header(input: &mut Bits) -> Option<(Code, Code)>
    ensures { result leaving input.new ≡ twin.header input.old }
{
    let hlit = input.number(5)?;
    let hdist = input.number(5)?;
    let hclen = input.number(4)?;
    require(hlit + 257 <= 286 && hdist + 1 <= 30)?;

    let mut length_code = [0; 19];
    for i in 0..hclen + 4 {
        length_code[LENGTH_CODE_ORDER[i]] = input.number(3)?;
    }
    require(is_complete(&length_code))?;

    let lengths = runs(&Code::new(&length_code), hlit + 257 + hdist + 1, input)?;
    let (literals, distances) = lengths.split_at(hlit + 257);
    require((is_complete(literals) || is_lone(literals)) && literals[256] > 0)?;
    require(is_complete(distances) || is_lone(distances) || is_empty(distances))?;
    Some((Code::new(literals), Code::new(distances)))
}

/// The lengths of both codes, which a run may span
fn runs(code: &Code, total: usize, input: &mut Bits) -> Option<Vec<usize>>
    ensures { result leaving input.new ≡ twin.runs code.now total input.old }
{
    let mut lengths = Vec::new();
    loop {
        let more = run(&lengths, code.symbol(input)?, input)?;
        lengths.extend_from_slice(&more);
        require(lengths.len() <= total)?;
        if lengths.len() == total {
            return Some(lengths);
        }
    }
}

/// The lengths that a symbol of the code length code stands for
fn run(before: &[usize], s: usize, input: &mut Bits) -> Option<Vec<usize>>
    ensures { result leaving input.new ≡ twin.run before.now s input.old }
{
    match s {
        0..=15 => Some(vec![s]),
        16 => Some(vec![*before.last()?; 3 + input.number(2)?]),
        17 => Some(vec![0; 3 + input.number(3)?]),
        _ => Some(vec![0; 11 + input.number(7)?]),
    }
}
