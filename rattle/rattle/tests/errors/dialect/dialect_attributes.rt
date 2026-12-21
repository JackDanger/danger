// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

mod unknown {
    #![dialect(Swift)]
}

mod twice {
    #![dialect(Rust)]
    #![dialect(Rattle)]
}

#[dialect(Rust)]
fn not_a_module() {}

// Nothing would read any of these.
#![tactic(auto)]
#![lang = "prelude"]

mod unread {
    #![macro_export]
    #![no_such_thing]

    #[tactic(auto)]
    fn with_a_tactic() {}

    #[macro_export]
    fn not_a_macro() {}
}
