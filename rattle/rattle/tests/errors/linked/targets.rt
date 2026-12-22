// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

unsafe extern "Rattle" {
    safe fn own();
}

#[unsafe(defines(own))]
fn here() {}

#[unsafe(defines(core::mem::forget))]
fn written() {}
