// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Only the variants of `noting` use this.

#![total]

unsafe extern "Rattle" {
    pub safe fn hook();
}

pub fn run() {
    hook()
}

pub mod token {
    unsafe extern "Rattle" {
        pub type Token;
    }
}
