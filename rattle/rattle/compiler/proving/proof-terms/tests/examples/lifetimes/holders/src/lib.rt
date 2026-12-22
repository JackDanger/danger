// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `&mut` ends while another field of its holder is lent or moved.

#[derive(Drop)]
pub struct Walker<'a> {
    seen: &'a mut u8,
    count: u8,
    errors: Vec<u8>,
    names: Vec<u8>,
}

impl<'a> Walker<'a> {
    fn new(seen: &'a mut u8) -> Self
        ensures { result.seen ≡ seen }
    {
        Walker {
            seen,
            count: 0,
            errors: Vec::new(),
            names: Vec::new(),
        }
    }

    fn walk(&mut self)
        ensures sets { self.new.seen.old ≡ 1 }
        ensures keeps { self.new.seen.new ≡ self.old.seen.new }
    {
        *self.seen = 1;
    }
}

fn beside_a_move(mut seen: u8) -> u8
    ensures { result ≡ 2 }
{
    let walker = Walker::new(&mut seen);
    *walker.seen = 2;
    let errors = walker.errors;
    seen
}

fn beside_a_flag(mut seen: u8, is_moved: bool) -> u8
    ensures { result ≡ 2 }
{
    let walker = Walker::new(&mut seen);
    if is_moved {
        drop(walker.errors);
    }
    *walker.seen = 2;
    seen
}

fn beside_a_loan(mut seen: u8) -> u8
    ensures { result ≡ 2 }
{
    let mut walker = Walker::new(&mut seen);
    *walker.seen = 2;
    let count = &mut walker.count;
    *count = seen;
    *count
}

/// It never mentions the field that ends.
fn unmentioned(mut seen: u8) -> u8
    ensures { result ≡ 1 }
{
    let mut walker = Walker::new(&mut seen);
    walker.walk();
    let errors = &walker.errors;
    let last = seen;
    errors.len();
    last
}

fn returns_a_field(seen: &mut u8) -> Vec<u8>
    ensures { seen.new ≡ 1 }
{
    let mut walker = Walker::new(seen);
    walker.walk();
    walker.errors
}

#[derive(Drop)]
struct Two<'a, 'b> {
    short: &'a mut u8,
    long: &'b mut u8,
    names: Vec<u8>,
}

fn beside_another(mut short: u8, long: &mut u8)
    ensures { long.new ≡ 2 }
{
    let two = Two {
        short: &mut short,
        long,
        names: Vec::new(),
    };
    *two.short = 2;
    let behind = &mut *two.long;
    *behind = short;
}

fn loops_after_a_match(target: Option<&mut u8>, again: bool) {
    if let Some(it) = target {
        *it = 1;
    }
    while again {}
}

fn matches_in_a_loop(target: &mut u8, again: bool) {
    let mut held = None;
    while again {
        held = Some(&mut *target);
        if let Some(it) = held {
            *it = 1;
        }
    }
}

fn gives_up_an_unused_field_once<T: Drop>(other: T, old: (&mut u8, T, bool)) -> bool {
    let new: (&mut u8, T, bool) = (old.0, other, true);
    new.2
}
