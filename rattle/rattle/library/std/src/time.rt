// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Clocks, and spans of time. Reading a clock is a system call, so it needs an unconfined function or `io` clauses.

mod clock;
mod instant;
mod system;

pub use core::time::{Duration, TryFromFloatSecsError};
pub(crate) use clock::encoded;
pub use instant::Instant;
pub use system::{SystemTime, SystemTimeError, UNIX_EPOCH};
