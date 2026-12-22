// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The parts that wait for a thread.

use crate::size_of_code;
use codegen::Unit;
use std::cmp::Reverse;
use std::sync::Arc;
use std::sync::atomic::AtomicUsize;
use std::sync::atomic::Ordering::Relaxed;

/// A backend pays for its tables when it first uses them, so another one has to have this much MIR
/// to compile.
const BYTES_PER_TURN: usize = 65536;

/// A part, and its place among the parts.
#[derive(Drop)]
pub struct Waiting {
    pub position: usize,
    pub part: Arc<Unit>,
    size: usize,
}

#[derive(Drop)]
pub struct Queue {
    parts: Vec<Waiting>,
    next: AtomicUsize,
}

impl Queue {
    /// The small parts come last, so that the threads finish at about the same time.
    pub fn largest_first(parts: &[Arc<Unit>]) -> Self {
        let mut waiting = Vec::with_capacity(parts.len());
        for part in parts {
            waiting.push(Waiting {
                position: waiting.len(),
                part: part.clone(),
                size: size_of_part(part),
            });
        }
        waiting.sort_by_key(|it| Reverse(it.size));
        Queue {
            parts: waiting,
            next: AtomicUsize::new(0),
        }
    }

    /// How many threads the work is worth.
    pub fn turns(&self) -> usize {
        let mut size = 0usize;
        for it in &self.parts {
            size = size.saturating_add(it.size);
        }
        self.parts.len().min(size / BYTES_PER_TURN + 1)
    }

    /// Each part goes to one caller.
    pub fn claim(&self) -> Option<&Waiting> {
        self.parts.get(self.next.fetch_add(1, Relaxed))
    }
}

fn size_of_part(part: &Unit) -> usize {
    let mut size = 0usize;
    for named in part.functions() {
        size = size.saturating_add(size_of_code(named));
    }
    size
}
