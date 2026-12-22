// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A value that is settled later, so that reading it takes a call's `ends`.

use core::marker::{Model, Owns};

#[derive(Drop)]
pub struct Token;

unsafe impl Owns for Token {
    ghost Value = { ℕ };
    ghost decode = { λ ends model. specs.number_of (ends (specs.number_of model)) };
    ghost reads_ends = { true };
    ghost definition = { specs.owns_nothing };
}

#[derive(Drop)]
pub struct Holder {
    token: Token,
}

impl Model for Holder {
    ghost Value = { ℕ };
    ghost Holder = { λ token. token };
}

pub fn open(holder: Holder) -> Token
    ensures { result ≡ holder }
{
    let Holder { token } = holder;
    token
}
