// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Headers that need the crate's own derived impls. Each body checks only if the trait solver finds
//! the witness that its header has.

#[derive(Clone, Copy)]
struct Plain;

#[derive(Clone, Copy)]
struct Generic<T>(T);

#[derive(Clone)]
struct CopyByHand;

impl Copy for CopyByHand {}

impl Clone for CopyByHand {
    fn clone(&self) -> Self {
        *self
    }
}

trait Pick { type Picked; }

impl<T: Clone + Drop> Pick for (T,) { type Picked = u8; }

impl<T: Send> Pick for [T; 1] { type Picked = u8; }

struct Holder<T: Pick>(T::Picked);

struct InField(Holder<(Plain,)>);

type InAlias = Holder<(CopyByHand,)>;

impl Holder<(Plain,)> {
    fn in_an_impl() -> Self { Holder::<(Plain,)>(0) }
}

fn in_a_signature() -> Holder<(Generic<u8>,)> { Holder::<(Generic<u8>,)>(0) }

fn in_a_field() -> InField { InField(Holder::<(Plain,)>(0)) }

fn in_an_alias() -> InAlias { Holder::<(CopyByHand,)>(0) }

fn a_marker_in_a_signature() -> Holder<[Generic<u8>; 1]> { Holder::<[Generic<u8>; 1]>(0) }
