// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use std::thread_local::{self, ThreadLocal};

fn stage_of_any(local: *const ThreadLocal<u8>) -> u64 {
    thread_local::stage(local)
}
