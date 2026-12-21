// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A type isn't hidden if another crate's private field reads `ends`.

use core::marker::Model;
use tokens::Holder;

#[derive(Drop)]
pub struct Ticket {
    holder: Holder,
}

impl Model for Ticket {
    ghost Value = { ℕ };
    ghost Ticket = { λ holder. holder };
}

pub fn open(ticket: Ticket) -> Holder
    ensures { result ≡ ticket }
{
    let Ticket { holder } = ticket;
    holder
}
