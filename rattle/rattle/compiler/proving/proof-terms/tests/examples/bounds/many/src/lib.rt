// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A total default body passes on a panic from any of its impl's many bounds.

#![total]

// It inherits `hash_slice`.
#[derive(PartialEq, Eq, Hash)]
struct Wide<A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P>(
    (A, B, C, D),
    (E, F, G, H),
    (I, J, K, L),
    (M, N, O, P),
);
