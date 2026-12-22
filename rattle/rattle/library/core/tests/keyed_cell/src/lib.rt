// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A desk hands out tickets through a `&`, and each is known to be that desk's.

#![total]

use core::cell::{HasKey, KeyedCell};

#[derive(Clone, Copy)]
pub struct Ticket {
    pub desk: u32,
    pub serial: u32,
}

impl HasKey for Ticket {
    ghost Key = { ℕ };

    ghost key = { λ it. it.desk };
}

#[derive(Drop)]
pub struct Desk {
    pub id: u32,
    next: KeyedCell<Ticket>,
    ghost is_its_own: { next.first.desk ≡ id },
}

impl Desk {
    pub fn new(id: u32) -> Desk
        ensures { result.id ≡ id }
    {
        Desk { id, next: KeyedCell::new(Ticket { desk: id, serial: 0 }) }
    }

    #[never_panics]
    pub fn issue(&self) -> Ticket
        ensures { result.desk ≡ self.now.id }
    {
        let ticket = self.next.replace(Ticket { desk: self.id, serial: 0 });
        self.next.replace(Ticket { desk: ticket.desk, serial: ticket.serial.wrapping_add(1) });
        ticket
    }
}

/// A generic type can hold one too.
#[derive(Drop)]
#[keyed_by(HasKey)]
pub struct Pair<T: HasKey> {
    left: KeyedCell<T>,
    right: KeyedCell<T>,
    ghost agree: { T-HasKey.key left.first ≡ T-HasKey.key right.first },
}

impl<T: HasKey> Pair<T> {
    pub fn into_values(self) -> (T, T)
        ensures { T-HasKey.key result.0 ≡ T-HasKey.key result.1 }
    {
        let Pair { left, right } = self;
        let old = right.replace(left.into_inner());
        (old, right.into_inner())
    }
}

pub fn second_of(id: u32) -> u32
    ensures { result ≡ id }
{
    let desk = Desk::new(id);
    desk.issue();
    desk.issue().desk
}

/// An allocator can use one, since it has no effects.
pub fn swapped(ticket: Ticket) -> Ticket
    spec { λ run. limited_to (λ _ _. no_effects) this-clauses run }
{
    let cell = KeyedCell::new(ticket);
    cell.replace(Ticket { desk: ticket.desk, serial: 1 });
    cell.into_inner()
}

/// Nor has its drop.
pub fn dropped(ticket: Ticket) -> Ticket
    spec { λ run. limited_to (λ _ _. no_effects) this-clauses run }
{
    let cell = KeyedCell::new(ticket);
    cell.replace(Ticket { desk: ticket.desk, serial: 1 })
}
