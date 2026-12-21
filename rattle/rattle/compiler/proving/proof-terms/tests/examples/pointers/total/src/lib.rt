// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A total function's own pointer is total if it calls that, though no callee's clause asks.

#[total]
fn idle() {}

#[total]
pub fn calls_its_own() {
    let step: fn() = idle;
    step()
}
