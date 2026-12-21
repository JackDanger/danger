// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `_` for several variants of a temporary drops nothing, and leaves no goal.

pub struct Stuck;

impl Drop for Stuck {
    #[partial]
    fn drop(&mut self) {
        loop {}
    }
}

#[derive(Drop)]
pub enum Slot<T> {
    Full(T),
    Marked(T, u8),
    Empty,
    Reserved(u8),
}

#[total]
fn slot<T>(mark: u8) -> Slot<T> {
    if mark == 0 {
        Slot::Empty
    } else {
        Slot::Reserved(mark)
    }
}

#[total]
pub fn stuck(mark: u8) -> Option<Stuck> {
    match slot(mark) {
        Slot::Full(it) => Some(it),
        Slot::Marked(it, _) => Some(it),
        _ => None,
    }
}

pub fn bytes(mark: u8) -> Vec<u8> {
    match slot(mark) {
        Slot::Marked(it, _) => it,
        Slot::Full(it) => it,
        _ => Vec::new(),
    }
}
