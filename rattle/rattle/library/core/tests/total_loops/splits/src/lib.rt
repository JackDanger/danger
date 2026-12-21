// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Loops over the parts of a slice end.

#![total]

pub fn longest_field(bytes: &[u8]) -> usize {
    let mut longest = 0;
    for field in bytes.split(|byte: &u8| *byte == b',') {
        longest = longest.max(field.len());
    }
    longest
}

pub fn has_empty_field(bytes: &[u8]) -> bool {
    bytes.rsplit(|byte: &u8| *byte == b',').any(|field: &[u8]| field.is_empty())
}

pub fn in_first_fields(bytes: &[u8], count: usize) -> usize {
    bytes.splitn(count, |byte: &u8| *byte == b',').fold(0, |sum: usize, field: &[u8]| sum.wrapping_add(field.len()))
}

pub fn has_long_line(bytes: &[u8]) -> bool {
    bytes.split_inclusive(|byte: &u8| *byte == b'\n').rev().any(|line: &[u8]| line.len() > 80)
}

pub fn has_long_run(bytes: &[u8]) -> bool {
    bytes.chunk_by(|one: &u8, next: &u8| *one == *next).any(|run: &[u8]| run.len() > 2)
}

pub fn reverse_fields(bytes: &mut [u8]) {
    for field in bytes.split_mut(|byte: &u8| *byte == b',') {
        field.reverse();
    }
}

pub fn reverse_runs(bytes: &mut [u8]) {
    for run in bytes.chunk_by_mut(|one: &u8, next: &u8| *one < *next).rev() {
        run.reverse();
    }
}
