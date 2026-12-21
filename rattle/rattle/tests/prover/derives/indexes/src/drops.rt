// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Drops that lead back to each other are stated alike in both steps, whichever type is declared first.

use crate::Id;

#[derive(Drop)]
pub struct Early<T> {
    pub value: T,
    pub edges: Vec<Edge<T>>,
}

#[derive(Drop)]
pub struct Edge<T> {
    pub weight: T,
    pub from: Id<Early<T>>,
    pub to: Id<Late<T>>,
}

#[derive(Drop)]
pub struct Late<T> {
    pub value: T,
    pub edge: Edge<T>,
}

pub fn give_back(early: Early<&mut u8>)
    ensures { early.value.new ≡ early.value.old }
{
    drop(early)
}
