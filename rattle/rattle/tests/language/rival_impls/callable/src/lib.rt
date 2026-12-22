// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A type that can be called at a private argument, which its interface doesn't show.

pub struct Callable<T>(T);

struct Hidden;

impl Fn<(u8,)> for Callable<Hidden> {
    type Output = u8;

    fn call(&self, arguments: (u8,)) -> u8 {
        arguments.0
    }
}
