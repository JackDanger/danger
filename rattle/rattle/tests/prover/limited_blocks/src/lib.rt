// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A limited function may make an `async` block that does more, since it doesn't run it.

fn boxed() -> u8 {
    *Box::new(1)
}

pub mod quiet {
    pub fn later() -> impl Future<Output = u8> + Drop {
        async { crate::boxed() }
    }

    pub fn holding(start: u8) -> impl Future<Output = u8> + Drop {
        async move { start | crate::boxed() }
    }
}
