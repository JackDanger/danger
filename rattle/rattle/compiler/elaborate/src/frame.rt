// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a coroutine's frame holds, and which of its variables share memory.

mod contents;
mod copies;
pub(crate) mod holdings;
mod liveness;
mod parameters;
mod sizes;
mod slots;
mod unreached;

pub(crate) use contents::Contents;
pub(crate) use liveness::Liveness;
pub(crate) use sizes::guess_size;
pub(crate) use slots::{Member, Slots};
