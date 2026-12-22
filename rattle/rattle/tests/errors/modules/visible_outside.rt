// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `pub(in path)` hides an item from what is outside that module.

mod outer {
    pub mod inner {
        pub(in crate::outer) fn within() {}
    }
}

fn outside() {
    outer::inner::within();
}
