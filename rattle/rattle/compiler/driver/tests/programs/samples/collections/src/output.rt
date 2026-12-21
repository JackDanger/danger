// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use crate::list::List;
use std::io;

pub fn read_all() -> List<u8> {
    let mut all = List::new();
    let mut buffer = [0; 256];
    loop {
        let Ok(count) = io::read(0, &mut buffer) else {
            return all;
        };
        if count == 0 {
            return all;
        }
        let mut index = 0;
        while index < count {
            all.push(buffer[index]);
            index += 1;
        }
    }
}

#[derive(Drop)]
pub struct Output {
    bytes: List<u8>,
}

impl Output {
    pub fn new() -> Output {
        Output { bytes: List::new() }
    }

    pub fn byte(&mut self, byte: u8) {
        self.bytes.push(byte);
    }

    pub fn number(&mut self, number: u64) {
        if number >= 10 {
            self.number(number / 10);
        }
        self.byte(b'0' + (number % 10) as u8);
    }

    pub fn signed(&mut self, number: i64) {
        if number < 0 {
            self.byte(b'-');
            self.number((0 as u64).wrapping_sub(number as u64));
        } else {
            self.number(number as u64);
        }
    }

    /// A letter, a number and the end of the line.
    pub fn line(&mut self, label: u8, number: u64) {
        self.byte(label);
        self.byte(b' ');
        self.number(number);
        self.byte(b'\n');
    }

    /// Says whether everything was written.
    pub fn finish(self) -> bool {
        let mut rest = self.bytes.as_slice();
        while rest.len() > 0 {
            let Ok(count) = io::write(1, rest) else {
                return false;
            };
            rest = rest.split_at(count).1;
        }
        true
    }
}
