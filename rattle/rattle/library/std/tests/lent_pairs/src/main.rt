// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A type whose invariant is about its keys can lend all of its values.

use std::slice::{PairsMut, pairs_mut};

#[derive(Drop)]
struct Keyed {
    items: Vec<(u8, u8)>,
    ghost small: { specs.AreSmall (specs.keys items) },
}

impl Keyed {
    fn each(&mut self) -> PairsMut<'_, u8, u8> {
        pairs_mut(self.items.as_mut_slice())
    }
}

#[total]
fn copy_keys(items: &mut [(u8, u8)])
    ensures { items.new ≡ specs.doubled items.old }
{
    for entry in pairs_mut(items) {
        *entry.1 = *entry.0;
    }
}

fn set_last(items: &mut [(u8, u8)])
    ensures { specs.keys items.new ≡ specs.keys items.old }
{
    if let Some((_, value)) = pairs_mut(items).next_back() {
        *value = 30;
    }
}

fn main() -> u8 {
    let mut keyed = Keyed { items: vec![(1, 0), (2, 0), (9, 0)] };
    let len = keyed.each().len();
    for (key, value) in keyed.each().rev() {
        *value = *key;
    }
    let mut items = [(4, 0), (5, 0)];
    copy_keys(&mut items);
    set_last(&mut items);
    set_last(&mut []);
    let is_copied = matches!(keyed.items.as_slice(), [(1, 1), (2, 2), (9, 9)]);
    if len == 3 && is_copied && items[0].1 == 4 && items[1].1 == 30 { 42 } else { 1 }
}
