// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// No one `T` makes `fn(T)` into `fn(&u8)`, so the impl doesn't apply to that.

struct Token<T>(*mut T);

impl<T> Copy for Token<fn(T)> {}

impl<T> Clone for Token<fn(T)> {
    fn clone(&self) -> Self {
        loop {}
    }
}

#[derive(Clone, Copy)]
struct Wrapper(Token<fn(&u8)>);

fn lose(token: Token<fn(&u8)>) {}
