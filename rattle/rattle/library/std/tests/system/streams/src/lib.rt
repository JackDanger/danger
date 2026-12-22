// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Claims that rest on what the library's streams do.

use std::collections::VecDeque;
use std::fs::File;
use std::fs::logged::Printer;
use std::io::{
    self, BufRead, BufReader, BufWriter, Cursor, Read, Seek, SeekFrom, StdoutSession, Write,
};

#[unconfined]
pub fn start_of_file<'a>(file: &mut File, buffer: &'a mut [u8]) -> io::Result<&'a [u8]> {
    let count = file.read(buffer)?;
    Ok(buffer.split_at(count).0)
}

#[unconfined]
pub fn rest_of_file(file: &mut File, bytes: &mut Vec<u8>) -> usize
    ensures kept { take (length bytes.old) bytes.new ≡ bytes.old }
    ensures counted { length bytes.old + result ≤ length bytes.new }
{
    file.read_to_end(bytes).unwrap_or(0)
}

#[total]
pub fn twice(bytes: &[u8]) -> Vec<u8>
    ensures { result ≡ bytes.now ++ bytes.now }
{
    let mut out = Vec::new();
    let _ = out.write_all(bytes);
    let _ = (&mut out).write(bytes);
    out
}

#[total]
pub fn header(mut input: &[u8]) -> Option<[u8; 4]>
    ensures { 4 ≤ length input.now → result ≡ Some (take 4 input.now) }
{
    let mut bytes = [0; 4];
    match input.read_exact(&mut bytes) {
        Ok(()) => Some(bytes),
        Err(_) => None,
    }
}

#[total]
pub fn store(bytes: &[u8], mut room: &mut [u8]) -> bool
    ensures { result ≡ true → room.new ≡ bytes.now ++ drop (length bytes.now) room.old }
{
    room.write_all(bytes).is_ok()
}

#[total]
pub fn through_a_queue(bytes: &[u8]) -> Vec<u8>
    ensures { result ≡ bytes.now }
{
    let (mut queue, mut out) = (VecDeque::new(), Vec::new());
    let _ = queue.write_all(bytes);
    let _ = queue.read_to_end(&mut out);
    out
}

#[total]
pub fn last_byte(bytes: Vec<u8>) -> u8
    requires { 0 < length bytes × length bytes < 2 ^ 32 }
    ensures { drop (length bytes - 1) bytes ≡ [ result ] }
{
    let mut cursor = Cursor::new(bytes);
    let mut last = [0];
    let _ = cursor.seek(SeekFrom::End(-1));
    let _ = cursor.read_exact(&mut last);
    last[0]
}

#[total]
pub fn patched(bytes: Vec<u8>, byte: u8) -> Vec<u8>
    requires { 0 < length bytes }
    ensures { result ≡ byte ∷ drop 1 bytes }
{
    let mut cursor = Cursor::new(bytes);
    let _ = cursor.write_all(&[byte]);
    cursor.into_inner()
}

pub fn buffered_header(input: &[u8]) -> Option<[u8; 4]>
    ensures { 4 ≤ length input.now → result ≡ Some (take 4 input.now) }
{
    let mut bytes = [0; 4];
    match BufReader::new(input).read_exact(&mut bytes) {
        Ok(()) => Some(bytes),
        Err(_) => None,
    }
}

pub fn first_field(input: &[u8]) -> Vec<u8>
    ensures { result ≡ specs.through 44 input.now }
{
    let mut field = Vec::new();
    let _ = BufReader::new(input).read_until(b',', &mut field);
    field
}

#[total]
pub fn buffered(bytes: &[u8]) -> Option<Vec<u8>>
    ensures { result ≡ Some bytes.now }
{
    let mut writer = BufWriter::new(Vec::new());
    let _ = writer.write_all(bytes);
    writer.into_inner().ok()
}

#[total]
pub fn buffered_until_dropped(bytes: &[u8], out: &mut Vec<u8>)
    ensures { out.new ≡ out.old ++ bytes.now }
{
    let _ = BufWriter::new(out).write(bytes);
}

#[total]
pub fn skip_two(input: &mut &[u8])
    requires { 2 ≤ length input.old.now }
    ensures { input.new.now ≡ drop 2 input.old.now }
{
    let _ = input.by_ref().take(2).read(&mut [0; 4]);
}

/// It prints under a claim that allows any write to standard output.
pub fn print(bytes: &[u8], out: StdoutSession) -> (io::Result<()>, StdoutSession)
    requires { specs.MayGoOn StdoutSession-ghosts.allows out (specs.IsAnyWrite 1) }
    ensures { result.0 ≡ Ok tt → specs.bytes_out 1 result.1.calls ≡ specs.bytes_out 1 out.calls ++ bytes.now }
{
    let mut printer = Printer::new(out);
    let answer = printer.write_all(bytes);
    (answer, printer.into_inner())
}
