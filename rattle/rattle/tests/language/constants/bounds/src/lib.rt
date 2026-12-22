// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An impl whose constant another crate reads.

pub trait Limit {
    const MOST: u8;
}

pub struct Small;

impl Limit for Small {
    const MOST: u8 = 40;
}
