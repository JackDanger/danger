// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A trait whose method lends from `self`.

trait Named {
    fn name(&self) -> &u8;
}

#[derive(Clone, Copy)]
struct Pet<'a> {
    name: &'a u8,
}

impl Named for Pet<'_> {
    fn name(&self) -> &u8 {
        self.name
    }
}

#[derive(Drop)]
struct Wrapped<T>(T);

impl<T: Named> Named for Wrapped<T> {
    fn name(&self) -> &u8 {
        self.0.name()
    }
}

fn copy_name<T: Named>(it: &T) -> u8 {
    *it.name()
}

fn lend_name<T: Named>(it: &T) -> &u8 {
    it.name()
}

fn lend_inner_name<'a, T: Named + 'a>(it: &'a Wrapped<T>) -> &'a u8 {
    lend_name(it)
}

fn if_named<T: Named>(it: &Wrapped<T>) -> Option<&T> {
    if *it.0.name() != 0 { Some(&it.0) } else { None }
}

fn of_a_local() -> bool {
    let name = 1;
    let pet = Wrapped(Pet { name: &name });
    copy_name(&pet) == *lend_inner_name(&pet)
}

fn through_a_box(pet: Box<Pet<'_>>) -> u8 {
    *pet.name
}

pub trait Lends {
    type Sent<'a>: Drop + Send;
    type Shared<'a>: Drop + Sync;
}

pub fn is_a_lender<T: Lends>(_it: &T) {}
