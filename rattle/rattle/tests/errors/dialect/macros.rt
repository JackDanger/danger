// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// A macro in the Rust dialect gets no implicit `Drop` when a Rattle module calls it.

mod ported {
    #![dialect(Rust)]

    #[macro_export]
    macro_rules! discarder {
        ($name:ident) => {
            fn $name<T>(_value: T) {}
        };
    }

    discarder!(accepted);
}

crate::discarder!(refused);
