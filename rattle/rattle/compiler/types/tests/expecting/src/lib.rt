// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Readers for tests. Each aborts unless what it is asked for is there.

#![targets("x86_64-linux")]

mod inference;
mod items;
mod tables;

pub use inference::ExpectInInference;
pub use items::{ExpectInClosedItems, ExpectInItems, new_item};
pub use tables::{ExpectInInterner, ExpectInTable};
