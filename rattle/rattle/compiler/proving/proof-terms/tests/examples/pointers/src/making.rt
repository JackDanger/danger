// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a pointer can be made from. At the default contract, none leaves a goal.

pub trait Weigh {
    fn weight(&self) -> u8;
}

impl Weigh for u8 {
    fn weight(&self) -> u8 {
        *self
    }
}

impl<T: Weigh> Weigh for (T, T) {
    fn weight(&self) -> u8 {
        self.0.weight() ^ self.1.weight()
    }
}

fn weigh<T: Weigh>(it: &T) -> u8 {
    it.weight()
}

fn width<const N: usize>() -> usize {
    N
}

pub fn with_bounds() -> (fn(&(u8, u8)) -> u8, fn() -> usize) {
    (weigh::<(u8, u8)>, width::<3>)
}

pub fn of_an_impl<T: Weigh + 'static>() -> fn(&(T, T)) -> u8 {
    Weigh::weight
}

pub fn of_a_bound<T: Weigh + 'static>() -> fn(&T) -> u8 {
    T::weight
}

// The function's signature may be any subtype of the pointer's.

fn first<'b, 'a>(kept: &'a u8, _: &'b u8) -> &'a u8 {
    kept
}

fn zero(_: &u8) -> &'static u8 {
    &0
}

fn follow(outer: &mut &u8) -> u8 {
    **outer
}

pub fn at_other_lifetimes() {
    let reordered: for<'a> fn(&'a u8, &u8) -> &'a u8 = first;
    let merged: for<'a> fn(&'a u8, &'a u8) -> &'a u8 = first;
    let shortened: fn(&u8) -> &u8 = zero;
    let without_its_bound: fn(&mut &u8) -> u8 = follow;
    let of_any_impl: fn(&str) -> usize = str::len;
}

fn same<#[may_dangle] T>(it: T) -> T {
    it
}

pub fn with_free_lifetimes<'a>(byte: &'a u8) -> &'a u8 {
    let constant: fn(&u8) -> &'a u8 = zero;
    let pass: fn(&'a u8) -> &'a u8 = same;
    pass(byte)
}

pub fn on_a_local() -> u8 {
    let (byte, pass) = (1u8, same::<&u8> as fn(_) -> _);
    *pass(&byte)
}
