// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Clauses and specs name scalar constants. Each `ensures` compares one with its use in code.

pub const LIMIT: u32 = 32768;
const LONGEST: u32 = 258;
const COMPUTED: u32 = twice(LIMIT);

mod signs {
    pub(crate) const LEAST: i128 = i128::MIN;
    pub(crate) const GREATEST: i8 = 127;
    pub(crate) const BACK: isize = -2;
}

const IS_ON: bool = true;
const LETTER: char = 'a';

pub struct Window;

impl Window {
    pub const ALL: u128 = u128::MAX;
}

const fn twice(n: u32) -> u32 {
    n.wrapping_mul(2)
}

#[total]
pub fn next(n: u32) -> u32
    requires { n < types.LIMIT }
    ensures { result ≤ types.LIMIT }
{
    n + 1
}

pub fn longest() -> u32
    ensures { specs.IsShort result }
{
    LONGEST
}

mod imported {
    ghost { from Rattle.limits.types use imported-LOW as low };

    const LOW: u8 = 1;

    pub fn least() -> u8
        ensures { result ≡ low }
    {
        LOW
    }
}

pub fn unsigned() -> (u32, u128)
    ensures { result ≡ (types.COMPUTED, types.impl-Window-ALL) }
{
    (COMPUTED, Window::ALL)
}

pub fn signed() -> (i128, i8, isize)
    ensures { result ≡ (types.signs-LEAST, types.signs-GREATEST, types.signs-BACK) }
{
    (signs::LEAST, signs::GREATEST, signs::BACK)
}

pub fn others() -> (bool, char)
    ensures { result ≡ (types.IS_ON, types.LETTER) }
{
    (IS_ON, LETTER)
}
