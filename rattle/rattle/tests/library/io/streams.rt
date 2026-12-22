// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::collections::VecDeque;
use std::io::prelude::*;
use std::io::{self, BufReader, BufWriter, Cursor, Error, ErrorKind, LineWriter, SeekFrom};

/// Gives two bytes at a time, is interrupted between them, and fails at a zero.
struct Trickle {
    bytes: &'static [u8],
    is_ready: bool,
}

fn trickle(bytes: &'static [u8]) -> Trickle {
    Trickle { bytes, is_ready: true }
}

impl Read for Trickle {
    fn read(&mut self, buffer: &mut [u8]) -> io::Result<usize> {
        self.is_ready = !self.is_ready;
        if !self.is_ready {
            return Err(ErrorKind::Interrupted.into());
        }
        if self.bytes.first() == Some(&0) {
            return Err(Error::new(ErrorKind::TimedOut, "stalled"));
        }
        let count = buffer.len().min(2);
        self.bytes.read(&mut buffer[..count])
    }
}

/// Shows each call, takes five bytes at a time, and fails once its room is used up.
#[derive(Debug)]
struct Loud {
    room: usize,
}

impl Write for Loud {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        println!("write {:?}", std::str::from_utf8(bytes));
        if self.room == 0 {
            return Err(Error::other(format!("no room for {}", bytes.len())));
        }
        let count = bytes.len().min(5).min(self.room);
        self.room -= count;
        Ok(count)
    }

    fn flush(&mut self) -> io::Result<()> {
        println!("flush");
        Ok(())
    }
}

fn readers() -> io::Result<()> {
    let mut three = [0; 3];
    let mut reader = trickle(b"abcde");
    println!("{:?} {three:?}", reader.read_exact(&mut three));
    println!("{:?}", reader.read_exact(&mut three));

    let mut text = String::from(">");
    println!("{:?} {text}", trickle(b"abcd\0").read_to_string(&mut text));
    println!("{:?} {text}", trickle(b"ab\xff").read_to_string(&mut text));

    let mut both = trickle(b"abc").chain(io::repeat(b'z')).take(6);
    println!("{} {}", io::read_to_string(both.by_ref().take(4))?, both.limit());
    for byte in both.bytes() {
        println!("{}", byte?);
    }

    let mut queue = VecDeque::new();
    println!("{:?}", io::copy(&mut trickle(b"queued"), &mut queue));
    println!("{}", io::read_to_string(queue)?);
    Ok(())
}

fn buffered_readers() -> io::Result<()> {
    for line in BufReader::with_capacity(3, trickle(b"one\r\n\ntwo\xff\nthree\r")).lines() {
        println!("{line:?}");
    }
    for part in Cursor::new("a,,bc,").split(b',') {
        println!("{:?}", part?);
    }

    let mut reader = BufReader::with_capacity(4, Cursor::new(b"ab cd\nefghij"));
    let mut line = String::new();
    println!("{} {} {line:?}", reader.skip_until(b' ')?, reader.read_line(&mut line)?);
    println!("{} {reader:?}", reader.stream_position()?);
    reader.seek_relative(-2)?;
    println!("{:?}", reader.buffer());
    println!("{} {:?}", reader.seek(SeekFrom::Current(3))?, reader.fill_buf()?);
    Ok(())
}

fn cursors() -> io::Result<()> {
    let mut growing = Cursor::new(vec![1u8, 2]);
    growing.seek(SeekFrom::End(2))?;
    growing.write_all(&[7, 8])?;
    println!("{:?} {growing:?}", growing.seek(SeekFrom::Current(-7)));

    let mut fixed = Cursor::new([0u8; 3]);
    println!("{:?} {fixed:?}", write!(fixed, "{}", 1234));

    let mut array = [0u8; 4];
    let mut room = &mut array[..];
    println!("{:?} {:?} {:?}", room.write(b"abc"), room.write(b"de"), room.write(b"f"));
    println!("{array:?}");
    Ok(())
}

fn buffered_writers() -> io::Result<()> {
    let mut writer = BufWriter::with_capacity(8, Loud { room: 22 });
    for part in ["abc", "defg", "hi", "0123456789", "jklmn"] {
        writer.write_all(part.as_bytes())?;
    }
    println!("{:?} {writer:?}", writer.flush());
    println!("{}", writer.into_inner().unwrap_err());

    let mut lines = LineWriter::new(Loud { room: 99 });
    for part in ["a", "b\nc\nd", "\n", "e\n", "f"] {
        lines.write_all(part.as_bytes())?;
    }
    Ok(())
}

fn greet(out: &mut dyn Write) -> io::Result<()> {
    out.write_all(b"7\n!")
}

fn objects() -> io::Result<()> {
    let mut bytes = Vec::new();
    greet(&mut bytes)?;

    let reader: Box<dyn BufRead> = Box::new(Cursor::new(bytes));
    let mut writer: Box<dyn Write> = Box::new(BufWriter::new(Loud { room: 99 }));
    for line in reader.lines() {
        write!(writer, "<{}>", line?)?;
    }
    Ok(())
}

fn main() -> io::Result<()> {
    println!("{0} {0:?}", Error::from_raw_os_error(111));
    readers()?;
    buffered_readers()?;
    cursors()?;
    buffered_writers()?;
    objects()
}
