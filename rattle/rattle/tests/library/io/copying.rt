// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::io::{self, ErrorKind, Read, Write};

/// It gives at most `most` bytes at a time, and every third call is interrupted.
struct Uneven {
    left: usize,
    most: usize,
    calls: usize,
}

impl Read for Uneven {
    fn read(&mut self, buffer: &mut [u8]) -> io::Result<usize> {
        self.calls += 1;
        if self.calls % 3 == 0 {
            return Err(ErrorKind::Interrupted.into());
        }
        let count = self.left.min(self.most).min(buffer.len());
        for byte in &mut buffer[..count] {
            self.left -= 1;
            *byte = self.left as u8;
        }
        Ok(count)
    }
}

/// It fails once it has `room` bytes.
struct Full {
    room: usize,
}

impl Write for Full {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        let count = bytes.len().min(self.room);
        self.room -= count;
        Ok(count)
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

fn main() -> io::Result<()> {
    for left in [0, 1, 511, 512, 513, 1024, 8192, 8704, 8705, 20000] {
        for most in [1, 511, 512, 513, 100000] {
            let mut copied = Vec::new();
            let count = io::copy(
                &mut Uneven {
                    left,
                    most,
                    calls: 0,
                },
                &mut copied,
            )?;
            let is_right = copied
                .iter()
                .rev()
                .enumerate()
                .all(|(index, byte)| *byte == index as u8);
            print!("{count} {} {is_right}; ", copied.len());
        }
        println!();
    }
    for room in [0, 100, 512, 600, 2000] {
        let answer = io::copy(&mut io::repeat(1).take(2000), &mut Full { room });
        println!("{:?}", answer.map_err(|error| error.to_string()));
    }
    Ok(())
}
