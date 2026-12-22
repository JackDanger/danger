// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Making, calling and dropping a `dyn`. `tests/programs/writers` has a `&mut dyn` of a generic type.

pub mod boxed;
pub mod generic;
pub mod hidden;
pub mod recursive;
pub mod remade;
pub mod states;
pub mod lent;
pub mod marked;
pub mod once;
pub mod opened;

pub trait Show {
    fn show(&self) -> bool;
}

pub fn discard(shown: Box<dyn Show + Drop + Send>) {}

impl Show for u8 {
    fn show(&self) -> bool {
        *self > 0
    }
}

pub fn show_any(shown: &(dyn Show + Sync)) -> bool {
    shown.show()
}

pub fn show_byte(byte: &u8) -> bool {
    show_any(byte)
}

pub trait Cell {
    ghost value: { Self → ℕ };

    fn get(&self) -> u8
        ensures { result ≡ value self.now };

    fn set(&mut self, to: u8)
        ensures { value self.new ≡ to };
}

impl Cell for u8 {
    ghost value = { λ it. it };

    fn get(&self) -> u8 {
        *self
    }

    fn set(&mut self, to: u8) {
        *self = to;
    }
}

pub fn set_any(cell: &mut (dyn Cell + Send), to: u8)
    ensures { dyn-Cell.value cell.new ≡ to }
{
    cell.set(to)
}

pub fn seven() -> u8
    ensures { result ≡ 7 }
{
    let mut byte = 0u8;
    set_any(&mut byte, 7);
    byte
}

pub fn set_twice(mut cell: &mut (dyn Cell + Send), first: u8, last: u8) {
    let lent = &mut cell;
    (*lent).set(first);

    let lent = &mut cell;
    (*lent).set(last);
}

pub trait Numbered {
    ghost number: { ℕ };

    fn get() -> u8
        ensures { result ≡ number };
}

pub fn number_of<D: core::object::DynDrop + Numbered>() -> u8
    requires { D-Numbered.number ≡ 1 }
{
    D::get()
}
