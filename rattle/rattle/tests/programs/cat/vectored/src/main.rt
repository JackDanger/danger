// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `cat`, with a list of buffers in each call. The input decides how many buffers a write has.

#![never_panics]

use std::io::{self, Errno, IoSlice, IoSliceMut};

const INPUT: u32 = 0;

const OUTPUT: u32 = 1;

const PIECE: usize = 11;

/// Every other piece is empty.
fn pieces<'a>(mut bytes: &'a [u8]) -> Vec<IoSlice<'a>>
    ensures { specs.joined result ≡ bytes.now }
{
    let mut list = Vec::new();
    while bytes.len() > PIECE {
        let (piece, rest) = bytes.split_at(PIECE);
        list.push(IoSlice::new(piece));
        list.push(IoSlice::new(rest.split_at(0).0));
        bytes = rest;
    }
    list.push(IoSlice::new(bytes));
    list
}

/// A write may stop inside any piece.
fn write_all(mut bytes: &[u8]) -> Result<(), Errno>
    requires { length bytes.now ≤ 8192 }

    requires io { specs.Behind io.old bytes.now }
    always io { specs.Own specs.Copying io.log }
    ensures io { elim result [ Ok _ ↦ specs.Behind io.new [] | Err _ ↦ specs.HasFailed io.new ] }
{
    while bytes.len() > 0 {
        let list = pieces(bytes);
        let written = io::write_vectored(OUTPUT, &list)?;
        bytes = bytes.split_at(written).1;
    }
    Ok(())
}

fn read(buffer: &mut [u8]) -> Result<usize, Errno>
    requires { 11 ≤ length buffer.old × length buffer.old ≤ 8192 }
    ensures { (count : ℕ) → result ≡ Ok count → count ≤ length buffer.old }

    requires io { specs.Behind io.old [] }
    always io { specs.Own specs.Copying io.log }
    ensures io { elim result [ Ok count ↦ specs.HasRead io.new count buffer.new | Err _ ↦ specs.HasFailed io.new ] }
{
    let (piece, rest) = buffer.split_at_mut(PIECE);
    let (empty, rest) = rest.split_at_mut(0);
    let mut list = [
        IoSliceMut::new(piece),
        IoSliceMut::new(empty),
        IoSliceMut::new(rest),
    ];
    io::read_vectored(INPUT, &mut list)
}

fn copy() -> Result<(), Errno>
    requires io { specs.Behind io.old [] }
    always io { specs.Own specs.Copying io.log }
    ensures io { elim result [ Ok _ ↦ specs.IsDone io.new | Err _ ↦ specs.HasFailed io.new ] }
{
    let mut buffer = [0; 8192];
    loop {
        let count = read(&mut buffer)?;
        if count == 0 {
            return Ok(());
        }
        write_all(buffer.split_at(count).0)?;
    }
}

#[never_panics]
fn main() -> u8
    always io { specs.Own specs.Copying io.log }
    ensures io { specs.Exits result (specs.all_calls io.log) }
{
    match copy() {
        Ok(()) => 0,
        Err(_) => 1,
    }
}
