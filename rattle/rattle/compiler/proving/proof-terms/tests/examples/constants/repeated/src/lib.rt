// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Repeats of constants that aren't `Copy`.

use core::sync::atomic::{AtomicBool, AtomicU32};

const ZERO: AtomicU32 = AtomicU32::new(0);

pub fn counters() -> [AtomicU32; 1000] {
    [ZERO; 1000]
}

pub fn flags<const N: usize>() -> [AtomicBool; N] {
    [const { AtomicBool::new(false) }; N]
}

const VACANT: Option<Box<&str>> = None;

pub fn vacant<'a>() -> [Option<Box<&'a str>>; 4] {
    [VACANT; 4]
}

#[derive(Drop)]
pub enum Label {
    Text(String),
    Number(u8),
}

const UNLABELED: Option<Label> = None;

pub fn unlabeled() -> [Option<Label>; 4] {
    [UNLABELED; 4]
}

pub fn unnamed() -> [Option<String>; 4] {
    [const { None }; 4]
}

#[derive(Drop)]
pub enum Square {
    Empty,
    Named(&'static str, [u8; 2]),
}

const START: Square = Square::Named("start", [0, 0]);

pub fn row() -> [Square; 8] {
    [START; 8]
}

pub fn board() -> [[Square; 8]; 8] {
    [const { [START; 8] }; 8]
}

pub fn tallies<const N: usize>() -> [[AtomicU32; 2]; N] {
    [const { [ZERO; 2] }; N]
}
