// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Types with a further level.

#![total]

use core::marker::Owns;

/// Its invariant is about every predicate at that level.
pub struct Seven<level l, level m> where l >= m + 1, logic l {
    pub byte: u8,
    ghost is_like_seven: { (P : ℕ → Type m) → P 7 → P byte },
}

impl<level l, level m> Copy for Seven<l, m> where l >= m + 1, logic l {}

pub struct Both<level l, level m> where l >= m + 1, logic l {
    pub first: Seven<l, m>,
    pub second: Seven<l, m>,
}

impl<level l, level m> Copy for Both<l, m> where l >= m + 1, logic l {}

pub fn seven<level l, level m>() -> Seven<l, m>
where
    l >= m + 1,
    logic l
{
    Seven { byte: 7 }
}

pub fn twice<level l, level m>(it: Seven<l, m>) -> Both<l, m>
where
    l >= m + 1,
    logic l
    ensures { result.second ≡ it }
{
    Both { first: it, second: it }
}

pub fn byte_of<level l, level m>(both: &Both<l, m>) -> u8
where
    l >= m + 1,
    logic l
    ensures { result ≡ 7 }
{
    both.second.byte
}

/// It owns a proof of some claim at that level, and has a ghost parameter there.
pub struct Witness<level l, level m> where l >= m + 1, logic l {}

unsafe impl<level l, level m> Owns for Witness<l, m> where l >= m + 1, logic l {
    ghost holds: { specs.Ends → specs.Model → Type m };

    ghost Value = { specs.Model };
    ghost decode = { λ _ it. it };
    ghost definition = { specs.witness {m, l} Witness-ghosts.holds };
}

pub fn pass<level l, level m>(it: Witness<l, m>) -> Witness<l, m>
where
    l >= m + 1,
    logic l
    requires { Witness-ghosts.holds this-call.ends it }
    ensures { Witness-ghosts.holds this-call.ends result }
{
    it
}

/// What it owns depends on the level of its field.
pub struct Handler<level m> {
    pub pointer: fn<m>(u8),
}

#[partial]
pub fn at_either<level a, level b>(handler: &Handler<{ max(a, b) }>) {
    let pointer = handler.pointer;
    pointer(1);
}

#[partial]
pub fn at_least_one<level a>(handler: &Handler<{ max(a, 1) }>) {
    let pointer = handler.pointer;
    pointer(1);
}

impl<level l, level m> Clone for Seven<l, m> where l >= m + 1, logic l {
    fn clone(&self) -> Self {
        *self
    }
}

impl<level l, level m> Clone for Both<l, m> where l >= m + 1, logic l {
    fn clone(&self) -> Self {
        *self
    }
}

/// It has a model, and bounds its level.
pub struct Counted<level l, level m> where l >= { m + 1 }, logic l {
    pub count: u8,
}

impl<level l, level m> core::marker::Model for Counted<l, m> where l >= { m + 1 }, logic l {
    ghost Value = { ℕ };
    ghost Counted = { λ count. count };
}

/// This takes `Counted`'s values as a parameter.
pub struct Held<level l, level m> where l >= { m + 1 }, logic l {
    pub counted: Counted<l, m>,
}

pub fn pass_held<level l, level m>(it: Held<l, m>) -> Held<l, m> where l >= { m + 1 }, logic l {
    it
}
