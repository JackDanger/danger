// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A measure, a size and an invariant that count what another crate's hidden type holds.

use core::marker::Model;
use piles::Pile;

#[total]
pub fn climb<T>(pile: &Pile<T>) -> usize {
    let mut index = 0;
    while index < pile.len() {
        index += 1;
    }
    index
}

#[total]
pub fn climb_from<T>(pile: &Pile<T>, index: usize) -> usize {
    if index < pile.len() { climb_from(pile, index + 1) } else { index }
}

/// Its name keeps its invariant, so it needs no law.
pub struct Marked<T> {
    pile: Pile<T>,
    mark: usize,
    ghost inside: { mark ≤ length pile },
}

pub fn above<T>(marked: &Marked<T>) -> usize {
    marked.pile.len() - marked.mark
}

pub struct Pallet<T> {
    pub pile: Pile<T>,
}

/// This one's doesn't, so it has an `is_parametric` goal.
pub struct Loaded<T> {
    pallet: Pallet<T>,
    ghost has_one: { 0 < length pallet.pile },
}

pub fn top<T>(loaded: &Loaded<T>) -> usize {
    loaded.pallet.pile.len() - 1
}

/// Its own law is proved from the pile's.
pub struct Tower<T> {
    pile: Pile<T>,
}

impl<T> Model for Tower<T> {
    ghost Value = { List T };
    ghost Tower = { λ pile. pile };
}
