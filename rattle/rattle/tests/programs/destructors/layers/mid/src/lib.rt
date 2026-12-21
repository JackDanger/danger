// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![total]

use low::{Counted, Named};

pub use low::Ticket;

pub fn ticket() -> Ticket {
    Ticket(1)
}

pub fn number_of<T: Counted>(it: &T) -> u8 {
    it.number()
}

pub fn later() -> impl Fn() -> u8 + Drop {
    || number_of(&ticket())
}

pub async fn eventually() -> u8 {
    number_of(&ticket())
}
