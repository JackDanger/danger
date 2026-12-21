// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A loop that returns a `&mut` into a recursive type.

pub enum List {
    Last(u8),
    Cons(u8, Box<List>),
}

#[total]
pub fn last_mut(mut list: &mut List) -> &mut u8
    ensures found { result.old ≡ specs.last list.old }
    ensures updates { list.new ≡ specs.set_last list.old result.new }
{
    loop {
        match list {
            List::Last(item) => return item,
            List::Cons(_, rest) => list = rest,
        }
    }
}
