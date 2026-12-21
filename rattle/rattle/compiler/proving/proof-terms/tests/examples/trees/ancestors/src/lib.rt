// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An iterator may hold a type whose fields no clause can see.

#![dialect(Rust)]

pub struct Scope<'a> {
    parent: Option<&'a Scope<'a>>,
    value: u8,
}

pub struct Ancestors<'a>(Option<&'a Scope<'a>>);

impl<'a> Iterator for Ancestors<'a> {
    type Item = u8;

    fn next(&mut self) -> Option<u8> {
        let scope = self.0?;
        self.0 = scope.parent;
        Some(scope.value)
    }
}

pub fn look_up<'a>(scope: &'a Scope<'a>, depth: usize) -> Option<u8> {
    Ancestors(Some(scope)).nth(depth)
}
