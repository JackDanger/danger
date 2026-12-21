// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#[rust_path = "a"]
extern "Rust" {
    type Empty;
    type Owned;
    type Named;
}

type Alias = Named;

impl std::marker::Model for Empty {
    ghost Value = { ⊥ };
}

unsafe impl std::marker::Owns for Owned {}

unsafe impl std::marker::Owns for Alias {}
