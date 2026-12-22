// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

pub struct Label(&'static str);

impl Label {
    pub const fn new(text: &'static str) -> Self {
        Label(text)
    }

    pub const fn len(&self) -> usize {
        self.0.len()
    }
}

/// No `const fn` of this crate names it.
pub struct Open(pub Label);
