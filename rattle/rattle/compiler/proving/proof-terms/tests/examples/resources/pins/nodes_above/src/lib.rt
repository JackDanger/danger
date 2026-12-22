// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Pins types whose `pin` fields are private to another crate.

use nodes::{Campsite, Stake, Tent};

pub struct All {
    pin stake: Stake,
    pin tent: Tent,
    pin site: Campsite,
}

pub fn set_up_all(all: &pin mut All) {
    all.stake.hammer();
    all.tent.pitch();
    nodes::set_up(&pin mut all.site)
}

pub struct Outer {
    pin site: Campsite,
}

pub fn set_up_outer(outer: &pin mut Outer) {
    nodes::set_up(&pin mut outer.site)
}
