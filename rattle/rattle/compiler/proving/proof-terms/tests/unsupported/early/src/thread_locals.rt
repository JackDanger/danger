// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Thread locals that can't be stated.

// Limit: A thread local that holds a type with ghost parameters, such as `File`.
// Error: what this thread local holds: a type here has ghost parameters
pub mod file {
    std::thread_local! {
        pub static LOG: Option<std::fs::File> = None;
    }
}
