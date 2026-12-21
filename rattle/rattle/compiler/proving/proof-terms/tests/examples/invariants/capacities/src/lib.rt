// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Ghost fields may name a const parameter in a type with a model, and in an enum.

use core::marker::Model;

#[derive(Clone, Copy)]
pub struct Counter<const N: usize> {
    count: usize,
    ghost fits: { count ≤ N },
}

impl<const N: usize> Model for Counter<N> {
    ghost Value = { ℕ };
    ghost Counter = { λ count. count };
}

impl<const N: usize> Counter<N> {
    pub fn new() -> Self
        ensures { result ≡ 0 }
    {
        Counter { count: 0 }
    }

    pub fn get(&self) -> usize
        ensures { result ≤ N }
    {
        self.count
    }

    pub fn fill(&mut self)
        ensures { self.new ≡ N }
    {
        self.count = N;
    }
}

#[derive(Drop)]
pub enum Slot<const LOW: usize, T, const HIGH: usize> {
    Empty,
    At {
        index: usize,
        value: T,
        ghost above: { LOW ≤ index },
        ghost below: { index ≤ HIGH },
    },
}

pub fn at_two<T>(value: T) -> Slot<1, T, 3> {
    Slot::At { index: 2, value }
}

fn index_of<T>(slot: &Slot<1, T, 3>) -> usize
    ensures { result ≤ 3 }
{
    match slot {
        Slot::Empty => 0,
        Slot::At { index, .. } => *index,
    }
}

pub fn at_most_four() -> usize
    ensures { result ≤ 4 }
{
    let mut counter = Counter::<4>::new();
    counter.fill();
    counter.get()
}

pub trait Weigh {
    ghost limit: { ℕ };
}

/// Its invariant names a bound's member too.
#[keyed_by(Weigh)]
pub enum Load<T: Weigh, const N: usize> {
    Nothing,
    Cargo {
        cargo: T,
        count: usize,
        ghost fits: { count ≤ N + T-Weigh.limit },
    },
}
