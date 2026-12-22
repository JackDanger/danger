// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Statements that were once weaker than their source. `../meaning` says what each has to be.

pub trait Run {
    fn run() -> u8 {
        loop {}
    }
}

pub struct Wrapper<T>(pub T);

impl<T: Run> Run for Wrapper<T> {}

pub trait Get<Key> {
    fn get<'r>(&'r self, key: Key) -> &'r u8;
}

pub struct Store(pub u8);

impl<'a> Get<&'a u8> for Store {
    fn get<'r>(&'r self, key: &'a u8) -> &'r u8 {
        &self.0
    }
}

pub struct View<'a>(pub &'a u8);

impl<'a> Get<bool> for View<'a> {
    fn get<'r>(&'r self, key: bool) -> &'r u8 {
        self.0
    }
}

#[total]
pub unsafe fn total_with_rows()
    spec rows { λ _ _. Unit }
{
}

#[never_panics]
pub unsafe fn calm_with_rows()
    spec rows { λ _ _. Unit }
{
}

fn main() -> u8
    ensures { result ≡ 3 }
{
    3
}
