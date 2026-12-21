// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A method that says `where Self: 'static` asks nothing of a type that borrows.

pub trait Source: Drop {
    fn pull(&self) -> u8;

    fn twice(self) -> Via<Self> {
        Via(self)
    }

    fn erased(self) -> Box<dyn Source>
    where
        Self: 'static,
    {
        Box::new(self)
    }

    fn erased_clone(&self) -> Box<dyn Source>
    where
        Self: Clone + 'static,
    {
        self.clone().erased()
    }

    fn or<Q: Source>(&self, other: &Q) -> u8 {
        self.pull() | other.pull()
    }

    fn erase_other<Q: Source + 'static>(&self, other: Q) -> Box<dyn Source> {
        other.erased()
    }
}

impl Source for u8 {
    fn pull(&self) -> u8 {
        *self
    }
}

impl Source for &u8 {
    fn pull(&self) -> u8 {
        **self
    }
}

#[derive(Clone, Drop)]
pub struct Via<P>(P);

impl<P: Source> Source for Via<P> {
    fn pull(&self) -> u8 {
        self.0.pull()
    }
}

#[total]
fn pull<P: Source>(source: &P) -> u8 {
    source.pull()
}

fn through_a_dyn<P: Source>(source: &P) -> u8 {
    let hidden: &dyn Source = source;
    hidden.pull()
}

pub fn at_a_borrow(byte: u8) -> u8 {
    let source = (&byte).twice();
    pull(&source) | through_a_dyn(&source) | 1u8.or(&source)
}

fn erase<P: Source + Clone + 'static>(source: P) -> u8 {
    pull(&source) | source.erased_clone().pull() | Via(source).erased().pull()
}

fn erase_built<P: 'static>(source: Via<P>) -> Box<dyn Source>
where
    Via<P>: Source,
{
    source.erased()
}

pub fn at_static_types() -> u8 {
    erase(1u8) | erase_built(Via(2u8)).pull() | 3u8.erase_other(4u8).pull()
}

pub trait Gate<Ticket>: Drop {
    fn admits(&self, ticket: &Ticket) -> bool;

    /// Any gate that lasts can be bolted to the station floor, whatever its make.
    fn bolted_down(self) -> Box<dyn Gate<Ticket>>
    where
        Ticket: 'static,
        Self: Gate<Ticket>,
        Self: 'static,
    {
        Box::new(self)
    }
}

#[derive(Drop)]
pub struct Turnstile {
    pub platform: u8,
}

#[derive(Drop)]
pub struct DayPass {
    pub first_platform: u8,
    pub last_platform: u8,
}

impl Gate<DayPass> for &Turnstile {
    fn admits(&self, ticket: &DayPass) -> bool {
        ticket.first_platform <= self.platform && self.platform <= ticket.last_platform
    }
}

fn install<Ticket: 'static, G: Gate<Ticket> + 'static>(gate: G) -> Box<dyn Gate<Ticket>> {
    gate.bolted_down()
}

pub fn boards(turnstile: &'static Turnstile, pass: &DayPass) -> bool {
    let entrance = install(turnstile);
    entrance.admits(pass)
}

pub trait Byte {
    fn get(self) -> u8;

    fn keep(self) -> &'static u8
    where
        Self: 'static;
}

impl<'a> Byte for &'a u8 {
    fn get(self) -> u8 {
        *self
    }

    fn keep(self) -> &'static u8
    where
        Self: 'static,
    {
        self
    }
}

/// `T` is `'static`, but not every `&'a T` is.
fn get<T: Drop + 'static>(it: T) -> u8
where
    for<'a> &'a T: Byte,
{
    (&it).get()
}

pub fn at_every_borrow() -> u8 {
    get(7u8)
}
