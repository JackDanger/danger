// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A function that claims what it prints needs no loop of its own.

#![never_panics]

use std::io;

pub fn print(text: &[u8]) -> io::Result<()>
    requires io { specs.Transfers 0 1 io.old [] [] }
    always io { specs.Own (specs.Printing text.now) io.log }
    ensures io { result ≡ Ok tt → specs.Transfers 0 1 io.new [] text.now }
{
    io::write_all(1, text)
}
