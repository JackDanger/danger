// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use core::ops::{Deref, DerefMove};

struct Wrapper(u8);

impl Deref for Wrapper {
    type Target = u8;
    fn deref(&self) -> &u8 { &self.0 }
}

impl DerefMove for Wrapper {
    fn deref_move(self) -> u8 { let Wrapper(it) = self; it }
}
