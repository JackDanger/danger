// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What makes a derived or an inherited method unconfined may be in another crate.

use noisy::{Inner, Log, Noisy, Quiet, Shout};

#[derive(Drop)]
pub struct Outer(Option<(Inner, u8)>);

#[derive(Clone, Drop)]
pub struct Calm(Option<Quiet>);

impl Log for Calm {}

pub trait Scream: Shout {
    fn scream(&self) {
        self.shout();
    }
}

impl Scream for Noisy {}

impl Scream for Quiet {}

pub fn confined(calm: Calm) -> Calm {
    Quiet.scream();
    calm.clone()
}

#[unconfined]
pub fn unconfined(_outer: Outer, calm: Calm) {
    Noisy.scream();
    calm.log();
}
