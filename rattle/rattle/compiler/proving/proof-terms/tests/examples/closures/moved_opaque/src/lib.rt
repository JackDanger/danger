// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A closure that is called once, and owns a returned closure that borrows.

fn reader<'a>(byte: &'a u8) -> impl Fn() -> u8 + Drop + use<'a> {
    move || *byte
}

pub fn read_later(byte: &u8) -> Option<u8> {
    let read = reader(byte);
    Some(1u8).map(move |_| read())
}
