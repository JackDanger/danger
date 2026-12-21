// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Parting an iterator's items among collections that don't panic doesn't panic.

use std::collections::VecDeque;

#[total]
pub fn halves(pairs: Vec<(u8, u8)>) -> (Vec<u8>, VecDeque<u8>) {
    pairs.into_iter().unzip()
}

#[never_panics]
pub fn small_and_large(numbers: Vec<u8>) -> (Vec<u8>, Vec<u8>) {
    numbers.into_iter().partition(|number| *number < 10)
}
