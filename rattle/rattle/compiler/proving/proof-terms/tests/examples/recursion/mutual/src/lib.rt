// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Functions that call each other. Only the total ones have goals.

pub fn ping(again: bool) -> bool {
    if again { pong(false) } else { true }
}

pub fn pong(again: bool) -> bool {
    if again { ping(false) } else { false }
}

#[total]
pub fn left(again: bool) -> bool {
    if again { right(false) } else { true }
}

#[total]
pub fn right(again: bool) -> bool {
    if again { left(false) } else { false }
}
