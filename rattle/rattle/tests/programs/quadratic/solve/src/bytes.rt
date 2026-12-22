// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Reading and writing numbers a byte at a time, so that no call can be short.

use std::io;

const INPUT: u32 = 0;
const OUTPUT: u32 = 1;

fn read_byte() -> Option<u8>
    always io { specs.Own (λ now. specs.ReadsAtMost io.old now 1) io.log }
    ensures io { specs.UnlessStopped result io.new λ byte. specs.Moves io.old io.new [ byte ] [] }
{
    let mut buffer = [0; 1];
    let Ok(count) = io::read(INPUT, &mut buffer) else {
        return None;
    };
    if count == 0 {
        return None;
    }
    Some(buffer[0])
}

fn write_byte(byte: u8) -> Option<()>
    always io { specs.Own (λ now. specs.WritesStartOf io.old now [ byte ]) io.log }
    ensures io { specs.UnlessStopped result io.new λ _. specs.Moves io.old io.new [] [ byte ] }
{
    let buffer = [byte; 1];
    let Ok(count) = io::write(OUTPUT, &buffer) else {
        return None;
    };
    if count == 0 {
        return None;
    }
    Some(())
}

pub fn read_number(size: u32) -> Option<u64>
    requires { size ≤ 8 }
    ensures { (number : ℕ) → result ≡ Some number → number < specs.limit size }
    always io { specs.Own (λ now. specs.ReadsAtMost io.old now size) io.log }
    ensures io {
        specs.UnlessStopped result io.new λ number. specs.Moves io.old io.new (specs.bytes_of size number) []
    }
{
    if size == 0 {
        return Some(0);
    }
    let low = read_byte()?;
    let high = read_number(size - 1)?;
    Some(high * 256 + low as u64)
}

pub fn write_number(number: u64, size: u32) -> Option<()>
    always io { specs.Own (λ now. specs.WritesStartOf io.old now (specs.bytes_of size number)) io.log }
    ensures io {
        specs.UnlessStopped result io.new λ _. specs.Moves io.old io.new [] (specs.bytes_of size number)
    }
{
    if size == 0 {
        return Some(());
    }
    write_byte((number % 256) as u8)?;
    write_number(number / 256, size - 1)
}
