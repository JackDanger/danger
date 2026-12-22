// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use lend::{Borrow, Lend, Query, View, Weigh, is_match, total, weigh_as};

#[derive(Clone, Copy)]
struct Held<'a> {
    byte: &'a u8,
}

impl<'a> Weigh for Held<'a> {
    ghost weight = { λ it. it.byte.now };

    fn weigh(&self) -> u8 {
        *self.byte
    }
}

impl<'a> PartialEq for Held<'a> {
    ghost eq = { λ x y. specs.is_eq (specs.nat_cmp x.byte.now y.byte.now) };
    ghost laws = { specs.equal_on (λ (x : Self). x.byte.now) (specs.of_ties specs.nat_total) };

    fn eq(&self, other: &Self) -> bool {
        *self.byte == *other.byte
    }
}

#[derive(Drop)]
struct Halves {
    left: u8,
}

impl Lend for Halves {
    type Item<'a> = Held<'a>;

    fn next<'a>(&'a mut self) -> Option<Held<'a>> {
        self.left /= 2;
        if self.left == 0 { None } else { Some(Held { byte: &self.left }) }
    }
}

impl View for Halves {
    type Of<'a> = Held<'a>;

    fn view<'a>(byte: &'a u8) -> Held<'a> {
        Held { byte }
    }
}

impl<'q> Query for Held<'q> {
    type At<'a> = Held<'a> where Self: 'a;

    fn shorten<'a>(self) -> Held<'a> where Self: 'a {
        self
    }
}

impl<'q> Borrow<Held<'q>> for Halves {
    fn borrow<'a>(&'a self) -> Held<'a> where Held<'q>: 'a {
        Held { byte: &self.left }
    }
}

fn total_by_table(mut items: Box<dyn for<'a> Lend<Item<'a> = Held<'a>> + Drop>) -> u8 {
    let mut sum = 0;
    while let Some(item) = items.next() {
        sum ^= item.weigh();
    }
    sum
}

fn main() -> u8
    ensures { result ≡ 21 }
{
    let sum = total(Halves { left: 9 });
    let key = Halves { left: total_by_table(Box::new(Halves { left: 9 })) };
    assert!(is_match(&key, Held { byte: &sum }));

    weigh_as::<Halves>(21)
}
