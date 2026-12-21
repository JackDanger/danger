// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Types, statics and thread locals for which no proof is generated.

pub mod statics;
pub mod thread_locals;
pub mod values;

pub struct Token(u8);

unsafe impl core::marker::Owns for Token {
    ghost Value = { Unit };
    ghost decode = { λ _ _. tt };
    ghost definition = { specs.owns_nothing };
}
