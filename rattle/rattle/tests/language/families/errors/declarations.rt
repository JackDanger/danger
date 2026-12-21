// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Each of these is a mistake.

trait Value {}

trait Lend {
    type Item<'a>;
}

trait Family {
    type Of<T: Value>;
}

trait Twice {
    type Of<T>;
    type Of<'a>;
}

impl Lend for u8 {}

impl Lend for u16 {
    type Item = u8;
}

impl Lend for u32 {
    type Item<T> = u8;
}

impl Family for u8 {
    type Of<T> = T;
}

impl Family for u16 {
    type Of<T: Value + Clone> = T;
}

type NoArguments<L: Lend> = L::Item;

type OnlyInResult<L: Lend> = for<'a> fn(L::Item<'a>) -> &'a u8;
