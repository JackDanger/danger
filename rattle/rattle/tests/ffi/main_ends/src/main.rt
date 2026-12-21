// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! If C ends `main`'s thread, the process lives until its other thread ends.

unsafe extern "C" {
    safe fn end_this_thread();
}

fn main() -> u8 {
    end_this_thread();
    1
}
