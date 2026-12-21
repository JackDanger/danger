// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Pointers to code that needs the lifetimes and types in the pointer's signature.

use core::cell::Cell;

pub struct Parser<'s> {
    next: &'s u8,
}

pub struct Rule<'s>(fn(&mut Parser<'s>) -> u8);

impl<'s> Parser<'s> {
    fn byte(&mut self) -> u8 {
        *self.next
    }

    fn rule() -> Rule<'s> {
        Rule(Self::byte)
    }

    pub fn parse(&mut self) -> u8 {
        let Rule(run) = Self::rule();
        run(self)
    }
}

pub enum Side<'a> {
    Left(&'a u8),
    Right(&'a u8),
}

pub fn constructor<'a>(is_left: bool) -> fn(&'a u8) -> Side<'a> {
    if is_left { Side::Left } else { Side::Right }
}

fn read(it: &u8) -> u8 {
    *it
}

/// Each call of `read` picks its lifetime, but this type has fixed it.
pub fn at_one_lifetime<'a>() -> fn(&'a u8) -> u8 {
    read
}

fn same<T>(it: T) -> T {
    it
}

pub fn at_any_type<T>() -> fn(T) -> T {
    same
}

pub fn at_a_local() -> u8 {
    let byte = 1u8;
    *at_any_type()(&byte)
}

pub trait Get {
    fn get(&self) -> &u8;
}

fn get<T: Get>(it: &T) -> &u8 {
    it.get()
}

/// The bound holds throughout `'a`, which each call keeps alive.
pub fn with_a_bound<'a, T: Get + 'a>() -> fn(&'a T) -> &'a u8 {
    get
}

pub struct Forever(pub &'static u8);

/// The closure's contract states its lifetime as `'static`.
pub fn at_static() -> fn(&'static u8) -> Forever {
    |it| Forever(it)
}

/// Here it states the result's lifetime as the parameter's.
pub fn at_equal_lifetimes<'a>() -> fn(Cell<&'a u8>) -> Cell<&'a u8> {
    |it| it
}

pub struct Hook<T>(fn(T) -> T);

pub fn in_a_closure<T>(hook: &Hook<T>, it: T) -> T {
    let run = |it| (hook.0)(it);
    run(it)
}
