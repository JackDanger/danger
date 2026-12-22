// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

mod native {
    #![dialect(Rattle)]

    pub struct Token;

    pub trait Keep {
        fn keep<T>(&self, value: T);
    }
}

// Rattle's linear types stay linear.
fn ignore<T>(_value: T) {}

fn by_a_parameter(token: native::Token) {
    ignore(token)
}

struct InAField(native::Token);

fn by_a_scope(_token: native::Token) {}

struct Bin;

// An impl can't add to its trait's bounds.
impl native::Keep for Bin {
    fn keep<T>(&self, _value: T) {}
}
