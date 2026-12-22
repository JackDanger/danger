// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A function with a module's name, beside items whose paths read like its `NAME-uses`.

pub mod config {
    pub fn uses() -> u8 {
        1
    }
}

pub fn config() -> u8 {
    config::uses()
}

pub mod count {
    pub static uses: u8 = 2;
}

pub fn count() -> u8 {
    count::uses
}
