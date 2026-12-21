// Copyright 2018 Developers of the Rand project.
//
// Licensed under the Apache License, Version 2.0 <LICENSE-APACHE or
// https://www.apache.org/licenses/LICENSE-2.0> or the MIT license
// <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your
// option. This file may not be copied, modified, or distributed
// except according to those terms.
// Modified by Anthropic, 2026-12-14

//! Random choices, which lean towards edge cases.

use mir::Format;

/// SplitMix64.
#[derive(Drop)]
pub struct Random {
    state: u64,
}

impl Random {
    pub fn new(seed: u64) -> Random {
        Random { state: seed }
    }

    pub fn word(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);

        let mixed = (self.state ^ (self.state >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        let mixed = (mixed ^ (mixed >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        mixed ^ (mixed >> 31)
    }

    pub fn below(&mut self, count: u32) -> u32 {
        assert!(count > 0, "there is nothing to choose from");
        (self.word() % count as u64) as u32
    }

    pub fn one_in(&mut self, count: u32) -> bool {
        self.below(count) == 0
    }

    pub fn pick<T: Copy>(&mut self, choices: &[T]) -> T {
        let index = self.below(choices.len() as u32);
        choices[index as usize]
    }

    /// An integer's bits, often next to a power of two or its negation.
    pub fn integer(&mut self, width: u32) -> u64 {
        let width = width.min(64);
        let power = 1u64 << self.below(width);
        let near_power = power.wrapping_add(self.below(3) as u64).wrapping_sub(1);

        let bits = match self.below(6) {
            0 => self.below(4) as u64,
            1 => near_power,
            2 => 0u64.wrapping_sub(near_power),
            3 => (1u64 << (width - 1)).wrapping_add(near_power),
            _ => self.word(),
        };
        bits & (u64::MAX >> (64 - width))
    }

    /// A float's bits, often a zero, an infinity, a NaN, a tie or the end of an integer type.
    pub fn float(&mut self, format: Format) -> u64 {
        let (width, fraction_width, bias) = float_fields(format);

        let exponent = match self.below(8) {
            0 => 0,
            1 => 2 * bias + 1,
            2 => self.below(2 * bias + 1),
            3 => bias + self.pick(&[7, 15, 22, 23, 31, 32, 51, 52, 62, 63, 63, 64]),
            4 => bias + self.below(65),
            _ => bias - 2 + self.below(5),
        };
        let fraction = if self.one_in(4) {
            0
        } else {
            self.integer(fraction_width)
        };

        (self.below(2) as u64) << (width - 1) | (exponent as u64) << fraction_width | fraction
    }
}

/// A format's width, its fraction's width and its exponent's bias.
pub fn float_fields(format: Format) -> (u32, u32, u32) {
    match format {
        Format::Binary32 => (32, 23, 127),
        Format::Binary64 => (64, 52, 1023),
    }
}
