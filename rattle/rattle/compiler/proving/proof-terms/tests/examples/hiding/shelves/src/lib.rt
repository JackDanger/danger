// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Types with private fields, for `shopping` to use.

use core::marker::{Model, PhantomData};

#[derive(Drop)]
struct Bracket(u8, Box<u16>);

#[derive(Drop)]
pub struct Shelf {
    bracket: Bracket,
    pub count: u8,
    weight: u32,
    pub label: Box<u8>,
}

#[derive(Clone, Copy)]
pub struct Size(pub u8, u16);

#[derive(Drop)]
pub struct Lent<'a, T> {
    pub uses: u8,
    pub item: &'a mut T,
    lender: &'a Shelf,
}

pub struct Bin {
    pub count: u8,
    pub capacity: u8,
    row: u8,
    ghost fits: { count ≤ capacity },
}

/// Other crates know nothing of its fields.
#[derive(Drop)]
pub struct Pile<T> {
    items: Vec<T>,
}

impl<T> Model for Pile<T> {
    ghost Value = { List T };
    ghost Pile = { λ items. items };
}

/// It is `Sync` whether or not `U` is.
pub struct Aisle<'a, T, U> {
    first: Option<Box<Bay<'a, T>>>,
    locked: std::sync::Mutex<U>,
    sign: (String, fn(u8) -> u8),
}

struct Bay<'a, T> {
    piles: [&'a Pile<T>; 2],
    next: Option<Box<Bay<'a, T>>>,
}

/// To the logic, it doesn't vary with `T`.
pub struct Ticket<T>(u8, PhantomData<fn() -> T>);

pub fn ticket<T>() -> Ticket<T> {
    Ticket(0, PhantomData)
}

pub fn heavy() -> Shelf
    ensures { result.weight ≡ 100 }
{
    Shelf { bracket: Bracket(0, Box::new(0)), count: 0, weight: 100, label: Box::new(0) }
}

pub fn lift(shelf: &Shelf)
    requires { shelf.now.weight ≡ 100 }
{
}

pub struct Tag<T>(*const u8, Vec<T>);

unsafe impl<T: Sync> Sync for Tag<T> {}

/// Its fields stay in this order, so no private one follows the public one.
#[repr(C)]
pub struct Padded {
    padding: u8,
    pub count: u32,
}
