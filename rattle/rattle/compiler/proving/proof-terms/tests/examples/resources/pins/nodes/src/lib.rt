// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Plain structs that pin a type whose `Owns` says what a pinned place holds.

use core::marker::{Owns, PhantomPinned, Unpin};

/// A thing with a label tied to it. The label is never pinned.
pub struct Labeled<Thing, Label>(Label, pin Thing);

impl<Thing: Unpin, Label> Unpin for Labeled<Thing, Label> {}

/// It stays where it was driven into the ground.
pub struct Stake(pin PhantomPinned);

unsafe impl Owns for Stake {
    ghost Value = { Unit };
    ghost decode = { λ _ _. tt };
    ghost definition = { specs.definition };
}

impl Stake {
    pub fn hammer(&pin mut self) {}
}

pub struct Tent {
    is_taut: bool,
    pin stake: Stake,
}

impl Tent {
    pub fn pitch(&pin mut self) {
        self.stake.hammer();
        self.is_taut = true;
    }
}

/// It pins the tent, and so the stake, through a type argument.
pub struct Campsite {
    pin plot: Labeled<Tent, u16>,
}

pub fn set_up(site: &pin mut Campsite) {
    let plot = &pin mut site.plot;
    let tent = &pin mut plot.1;
    tent.pitch();
}

/// Its stake isn't pinned, so it is `Unpin`.
pub struct Loose {
    pin wrapped: Labeled<u8, Stake>,
}

fn is_unpin<T: Unpin>(_it: &T) {}

pub fn loose(it: &Loose) {
    is_unpin(it)
}

pub trait Finish {
    fn finish(pin self);
}

impl Finish for Stake {
    /// Giving up a pinned state takes a proof by hand.
    fn finish(pin self) {
        loop {}
    }
}

impl Finish for Tent {
    fn finish(pin self) {
        self.stake.finish()
    }
}
