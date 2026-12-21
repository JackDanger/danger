// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Text and slots, in code that can't abort for lack of memory.

#![total]

use std::alloc::AllocError;
use std::slot::Slots;

pub mod in_place {
    #[never_panics]
    pub fn shouted(mut text: String) -> Vec<u8> {
        if text.capacity() > 4 {
            text.make_ascii_uppercase();
        }
        text.into_bytes()
    }
}

#[never_panics]
pub fn shorten(text: &mut String) {
    text.pop();
    text.retain(|it| it != ' ');
    if *text < String::new() {
        text.clear();
    }
}

#[never_panics]
pub fn two_bytes(first: u8, second: u8) -> Result<String, AllocError> {
    let mut bytes = Vec::new();
    if bytes.try_push(first).is_err() || bytes.try_push(second).is_err() {
        return Err(AllocError);
    }
    let mut text = String::from_utf8(bytes).unwrap_or(String::new());
    text.shrink_to_fit();
    Ok(text)
}

#[never_panics]
pub fn has_room(count: usize) -> bool {
    match Slots::<u64>::try_with_capacity(count) {
        Ok(slots) => slots.capacity() == count,
        Err(_) => false,
    }
}
