// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! C's 512 KiB of frames fit in `foreign_stack` even at the stack's limit, so it is the Rattle code that overflows.

fn descend() -> u32 {
    probes::use_stack(128) ^ descend()
}

fn main() -> u8 {
    (descend() % 256) as u8
}
