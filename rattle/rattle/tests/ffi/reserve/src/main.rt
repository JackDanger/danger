// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! C has room for 64 KiB of frames even at the stack's limit, so it is the Rattle code that overflows.

fn descend() -> u32 {
    probes::use_stack(16) ^ descend()
}

fn main() -> u8 {
    (descend() % 256) as u8
}
