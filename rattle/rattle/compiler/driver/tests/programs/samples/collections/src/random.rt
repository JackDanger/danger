// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

pub fn mix(value: u64) -> u64 {
    let spread = (value ^ (value >> 33)).wrapping_mul(0xcae2670d336d4769);
    spread ^ (spread >> 26)
}

#[derive(Clone, Copy)]
pub struct Random {
    state: u64,
}

impl Random {
    pub fn new(seed: u64) -> Random {
        Random { state: seed }
    }

    pub fn next(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0xd693432c620ab663);
        mix(self.state)
    }

    pub fn below(&mut self, bound: u64) -> u64 {
        (self.next() >> 11) % bound
    }
}
