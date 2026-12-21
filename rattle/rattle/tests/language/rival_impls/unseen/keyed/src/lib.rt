// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Two impls that only a bound keeps apart, and a type that remembers each.

#![dialect(Rust)]

pub trait Quarry {
    type Stone;
}

pub enum Wagon<Load, Q: Quarry> {
    Loaded(Load),
    Sample(Q::Stone),
}

pub trait Weighed {}

pub trait Tolled: Weighed {}

impl<Q: Quarry> Weighed for Wagon<[Q; 2], Q> {}

impl<Q: Quarry> Weighed for Wagon<[Option<Q::Stone>; 2], Q> {}

impl<Q: Quarry> Tolled for Wagon<[Option<Q::Stone>; 2], Q> {}

#[keyed_by(Weighed)]
pub struct Ticket<W: Weighed> {
    pub wagon: W,
}

#[keyed_by(Tolled)]
pub struct Receipt<W: Tolled> {
    pub wagon: W,
}

pub fn weigh<Q: Quarry>(load: [Q; 2]) -> Ticket<Wagon<[Q; 2], Q>> {
    Ticket {
        wagon: Wagon::Loaded(load),
    }
}

pub fn toll<Q: Quarry>(stone: Q::Stone) -> Receipt<Wagon<[Option<Q::Stone>; 2], Q>> {
    Receipt {
        wagon: Wagon::Sample(stone),
    }
}

pub fn couple<W: Weighed + Tolled>(ticket: Ticket<W>, receipt: Receipt<W>) -> [W; 2] {
    [ticket.wagon, receipt.wagon]
}
