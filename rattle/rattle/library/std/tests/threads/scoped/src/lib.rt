// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A scoped thread's postcondition reaches whoever joins it.

use std::thread::Scope;

#[partial]
pub fn seven(scope: &Scope<'_>) -> u32
    ensures { result ≡ 7 }
{
    let worker = scope.spawn(|| ensures { result ≡ 7 } { 7u32 });
    worker.join()
}

#[partial]
pub fn never_panics() -> u32
    panics_only_if { ⊥ }
{
    std::thread::scope(|_| panics_only_if { ⊥ } { 1u32 })
}
