// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A visibility names only a module around the item.

mod other {}

mod outer {
    pub mod inner {
        pub(in crate::outer) fn within() {}

        pub(in crate::other) fn beside() {}

        pub(in crate::outer::inner::deeper) fn below() {}

        pub(in outer) fn relative() {}
    }
}
