// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a call that loops does to a slice or a vector takes one lemma.

use std::io::{self, BufRead, BufReader, BufWriter, Cursor, IoSlice, IoSliceMut, Read, Write};

#[partial]
pub fn copied(bytes: &[u8]) -> Vec<u8>
    ensures { result ≡ bytes.now }
{
    let (mut from, mut to) = (bytes, Vec::new());
    let _ = io::copy(&mut from, &mut to);
    to
}

#[partial]
pub fn read_all(bytes: &[u8]) -> Vec<u8>
    ensures { result ≡ bytes.now }
{
    let (mut from, mut to) = (Cursor::new(bytes), Vec::new());
    let _ = from.read_to_end(&mut to);
    to
}

#[partial]
pub fn buffered(bytes: &[u8]) -> usize
    ensures { result ≤ length bytes.now }
{
    let (mut from, mut line) = (BufReader::new(bytes), Vec::new());
    let _ = from.read_until(10, &mut line);
    line.len()
}

#[partial]
pub fn written(bytes: &[u8]) -> Vec<u8>
    ensures { result ≡ bytes.now }
{
    let mut to = BufWriter::new(Vec::new());
    let _ = to.write_all(bytes);
    match to.into_inner() {
        Ok(inner) => inner,
        Err(_) => bytes.to_vec(),
    }
}

#[partial]
pub fn line(text: &str) -> usize
    ensures { result ≤ length text.now }
{
    let (mut from, mut line) = (text.as_bytes(), String::new());
    let _ = from.read_line(&mut line);
    line.len()
}

#[partial]
pub fn buffered_line(text: &str) -> usize
    ensures { result ≤ length text.now }
{
    let (mut from, mut line) = (BufReader::new(text.as_bytes()), String::new());
    let _ = from.read_line(&mut line);
    line.len()
}

#[partial]
pub fn taken(bytes: &[u8]) -> Vec<u8>
    ensures { result ≡ take 4 bytes.now }
{
    let mut to = Vec::new();
    let _ = bytes.take(4).read_to_end(&mut to);
    to
}

#[total]
pub fn advanced(bytes: &[u8]) -> Vec<u8>
    requires { 2 ≤ length bytes.now }
    ensures { result ≡ drop 2 bytes.now }
{
    let mut item = IoSlice::new(bytes);
    item.advance(2);
    item.to_vec()
}

#[total]
pub fn through_lists(mut from: &[u8], room: &mut [u8], to: &mut Vec<u8>) {
    let _ = from.read_vectored(&mut [IoSliceMut::new(room)]);
    let _ = to.write_vectored(&[IoSlice::new(room), IoSlice::new(from)]);
}
