// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A private thread local, which other crates name by a type.

#![total]

access::thread_local! {
    static LAST: u8 = 0;
}

#[uses(LAST)]
pub struct Ticket(pub u8);

impl Drop for Ticket {
    fn drop(&mut self) {
        LAST.replace(self.0);
    }
}

pub trait Named {
    fn number(&self) -> u8;
}

pub trait Counted: Named {}

impl Named for Ticket {
    fn number(&self) -> u8 {
        LAST.replace(self.0)
    }
}

impl Counted for Ticket {}
