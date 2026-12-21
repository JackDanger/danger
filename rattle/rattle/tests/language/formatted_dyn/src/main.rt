// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `dyn` that doesn't list `Drop` can be formatted.

use std::fmt::{Debug, Display};

#[unconfined]
fn show(shown: &dyn Display, debugged: &(dyn Debug + Sync)) -> String {
    format!("{shown}{debugged:?}")
}

#[unconfined]
fn main() -> u8 {
    (show(&1u8, &2u8) != "12") as u8
}
