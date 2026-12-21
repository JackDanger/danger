// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Uses what `low` declares, and defines none of it.

#![total]

use low::token::{Tagged, Token};

pub fn after_next(value: u8) -> u8
    requires { value < 50 }
    ensures { result ≡ value + 2 }
{
    low::next(low::next(value))
}

fn sent<T: Send + Unpin>(it: T) -> T {
    it
}

pub fn tag(token: Option<Token>) -> Option<Tagged> {
    Some(sent(Tagged(sent(token?), 1)))
}
