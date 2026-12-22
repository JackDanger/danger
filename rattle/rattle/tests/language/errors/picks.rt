// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Each of these is refused, since it has two readings, or would if core had more impls.

#[derive(Clone, Copy)]
struct Source;

impl Into<u8> for Source {
    fn into(self) -> u8 {
        1
    }
}

// A `From<Source>` for another number could compete with this impl.
fn by_into() {
    let mut number = 0;
    number = Source.into();
}

unsafe trait Tag {
    ghost id: { ℕ } = { 0 };
}

unsafe impl Tag for u8 {}

fn assumed() where u8: Tag {}
