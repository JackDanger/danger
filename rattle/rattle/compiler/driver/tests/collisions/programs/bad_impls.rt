// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each impl lacks a member, has one too many, or overlaps another.

#![dialect(Rust)]

// id: app::Speak::spare

trait Speak {
    fn loud(&self) -> u8;

    fn soft(&self) -> u8 {
        1
    }
}

impl Speak for u8 {
    fn soft(&self) -> u8 {
        2
    }
}

impl Speak for u16 {
    fn loud(&self) -> u8 {
        3
    }

    fn spare(&self) -> u8 {
        4
    }
}

trait Marker {}

struct Local;

impl Marker for Local {}

impl Marker for Local {}
