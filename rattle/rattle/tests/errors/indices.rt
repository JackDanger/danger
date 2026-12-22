// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use core::ops::{DerefSlice, Index, Mul};

#[derive(Drop)]
struct ReadOnly([u8; 4]);

impl DerefSlice for ReadOnly {
    type Elem = u8;

    fn deref(&self) -> &[u8] {
        &self.0
    }
}

impl Index<bool> for Flags {
    type Output = u8;

    fn index(&self, _: bool) -> &u8 {
        &self.0
    }
}

fn unborrowed(bytes: ReadOnly) {
    let all = *bytes;
    let some = bytes[1..];
}

fn lends_shared(mut bytes: ReadOnly) {
    let some = &mut bytes[1..];
}

fn writes_element(mut bytes: ReadOnly) {
    bytes[0] = 1;
}

fn writes_by_index(mut bytes: Flags) {
    bytes[true] = 1;
}

fn narrow_range(bytes: &[u8]) -> &[u8] {
    &bytes[..1u32]
}

fn reads_while_lent(bytes: &mut [u8]) -> &mut [u8] {
    &mut bytes[..bytes.len()]
}

fn no_conversion(result: Result<u8, bool>) -> Result<u8, ReadOnly> {
    Ok(result?)
}

impl<T> Mul<ReadOnly> for T {
    type Output = T;

    fn mul(self, _: ReadOnly) -> T {
        self
    }
}

#[derive(Drop)]
struct Flags(u8);
