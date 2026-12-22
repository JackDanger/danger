// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Goals see a shift or a complement as arithmetic, on a word too.

const THICKEST: usize = 1 << 6;

/// Each fold of a sheet of paper doubles its layers.
pub fn layers(folds: u32) -> usize
    requires { folds ≤ 6 }
    ensures { result ≡ 2 ^ folds }
{
    1 << folds
}

pub fn middle_color(colors: &[u8; THICKEST], folds: u32) -> u8
    requires { folds ≤ 6 }
{
    colors[1 << folds >> 1]
}

/// The four seasons come around again each year.
pub fn rainfall(by_season: &[u16; 4], seasons_passed: usize) -> u16 {
    by_season[seasons_passed & 3]
}

pub fn all_ones(word: usize) -> usize {
    word + !word
}

pub fn eighth(offset: isize) -> isize
    requires { pos 0 ≤ℤ offset }
    ensures { result ≤ℤ offset }
{
    offset >> 3
}

pub fn scaled(offset: isize, bits: i8) -> isize
    requires { pos 0 ≤ℤ bits × bits <ℤ pos 32 }
{
    offset << bits
}
