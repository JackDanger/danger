// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A spreadsheet: the smallest program that needs everything in the engine, with its queries proved
//! pure. Its tests cover what the engine's contracts leave open, which is how much it reruns.

#![targets("x86_64-linux")]
#![total]

mod cells;
#[cfg(test)]
mod fickle;
#[cfg(test)]
mod inputs;
#[cfg(test)]
mod peek;
mod queries;
#[cfg(test)]
mod tests;

pub use cells::{Formula, Key, Value};
pub use queries::Sheet;
