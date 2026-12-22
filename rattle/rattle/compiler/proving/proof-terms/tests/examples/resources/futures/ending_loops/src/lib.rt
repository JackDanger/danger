// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Loops under a written `total_if`, which is about one poll.

#[total]
fn work() {}

#[total]
async fn pause() {}

pub async fn in_branch(is_busy: bool, count: u8)
    total_if { count ≡ 3 }
{
    for _ in 0..count {
        if is_busy {
            work();
        }
    }
}

pub async fn nested(count: u8)
    total_if { ⊤ }
{
    for _ in 0..count {
        for _ in 0..count {
            work();
        }
    }
}

pub trait Task {
    fn run(&self);
}

/// Its clause reads the poll, and its iterator outlasts that.
pub async fn run_for_each(task: &dyn Task, items: &[u8])
    total_if { CallsEnd this-call task.now }
    panics_only_if { ⊤ }
{
    for _ in items {
        task.run();
        pause().await;
    }
}
