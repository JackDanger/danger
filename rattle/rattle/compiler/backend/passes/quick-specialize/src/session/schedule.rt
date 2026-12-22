// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Shares a walk over items, and over the instances that they call, among threads.
//!
//! Each thread has a session of its own. What it makes of an item or an instance is its
//! [`Visitor`]'s concern, and no proof relies on which thread makes what.

mod locks;
mod progress;
mod queue;
mod thread;

pub use locks::Locks;
pub use queue::{Queue, Task};
pub use thread::{Taken, Visitor, take_tasks};
