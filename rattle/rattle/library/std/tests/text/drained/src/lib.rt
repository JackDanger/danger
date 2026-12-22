// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A string's `Drain` names its lender's last value `new`, so that a precondition's plain path to it is refused.

use std::string::Drain;

pub fn unread_len(part: &Drain<'_>) -> usize
    ensures { result ≡ length part.now.left }
{
    part.as_str().len()
}

pub fn finish(part: Drain<'_>)
    ensures { part.new ≡ part.others }
{
    drop(part);
}
