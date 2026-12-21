// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An `impl Owns` that names a type whose name keeps its invariants.

use bag::Bag;
use core::marker::Owns;

pub struct Marked<T> {
    bag: Bag<T>,
    is_empty: bool,
    ghost marks: { is_empty ≡ true → bag ≡ None },
}

pub struct Owner<T> {
    first: Marked<T>,
    second: Marked<Option<T>>,
}

unsafe impl<level l, T> Owns for Owner<T> logic l {
    ghost Value = { ℕ };
    ghost decode = { λ _ _. 0 };
    ghost keeps_invariants = { true };
    ghost definition = {
        specs.owns_both {l} (types.Marked-name {l} T-name Marked-invariants) Marked-invariants-2
    };
}

/// Its name has a ghost parameter too.
pub struct Guarded<T> {
    inner: Marked<T>,
}

unsafe impl<level l, T> Owns for Guarded<T> logic l {
    ghost guard: { specs.Ends → specs.Model → Type l };
    ghost Value = { ℕ };
    ghost decode = { λ _ _. 0 };
    ghost keeps_invariants = { true };
    ghost definition = {
        specs.owns_both {l} (types.Marked-name {l} T-name Marked-invariants) Guarded-ghosts.guard
    };
}

pub struct Holder<T> {
    pub owner: Owner<T>,
}

pub fn hold<T>(owner: Owner<T>) -> Holder<T> {
    Holder { owner }
}

pub fn bytes(owner: Owner<u8>) -> Owner<u8> {
    let Holder { owner } = hold(owner);
    owner
}

pub fn pass_on<T>(guarded: Guarded<T>) -> Guarded<T> {
    guarded
}
