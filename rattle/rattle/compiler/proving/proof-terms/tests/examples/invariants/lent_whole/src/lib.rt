// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! One way into a join lends a whole value to the caller, and another has its invariant broken.

pub struct Cursor {
    at: u8,
    end: u8,
    mark: u8,
    ghost fits: { at ≤ end },
}

impl Cursor {
    fn marked(&mut self) -> Option<&u8> {
        Some(&self.mark)
    }

    pub fn restart(&mut self, shows: bool) -> Option<&u8> {
        self.at = 0;
        if shows { self.marked() } else { None }
    }
}

pub struct Lexer {
    cursor: Cursor,
    depth: u8,
    ghost is_shallow: { depth < 9 },
}

impl Lexer {
    fn marked(&mut self) -> Option<&u8> {
        Some(&self.cursor.mark)
    }

    pub fn lend_outer(&mut self, shows: bool) -> Option<&u8> {
        self.cursor.at = 0;
        if shows { self.marked() } else { None }
    }

    pub fn lend_inner(&mut self, shows: bool) -> Option<&u8> {
        self.cursor.at = 0;
        if shows { self.cursor.marked() } else { None }
    }
}
