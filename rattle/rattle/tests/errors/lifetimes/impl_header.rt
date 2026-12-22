// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

struct Borrows<'a, T>(&'a T);

impl<'a, T: Fn() + Drop> Borrows<'a, T> {
    fn assumes(value: T) -> Box<dyn Fn() + Drop + 'a> {
        Box::new(value)
    }
}

fn must_show<T: Fn() + Drop>(value: T) -> Box<dyn Fn() + Drop> {
    Borrows::assumes(value)
}
