// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// An error in a constant ends the build before other bodies are checked, so this one is alone.

#[thread_local]
static COUNT: u8 = 0;

pub const ESCAPES: &u8 = unsafe { &COUNT };
