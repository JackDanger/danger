// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Clauses and specs name statics and arrays. Each `ensures` compares one with its use in code.

ghost { from native.List use get_elem? as at };

static COUNT: u16 = 300;
static ROWS: [u8; 3] = [3, 1, 2];
const STEPS: [i8; 2] = [-128, 127];
static FLAGS: [bool; 4] = [true; 4];
const PRIMES: [u32; 3] = [2, 3, 5];

pub fn count() -> u16
    ensures { result ≡ types.COUNT }
{
    COUNT
}

pub fn rows() -> &'static [u8; 3]
    ensures { result.now ≡ types.ROWS }
{
    &ROWS
}

pub fn row(index: usize) -> u8
    requires { index < 3 }
    ensures { at types.ROWS index ≡ Some result }
{
    ROWS[index]
}

pub fn steps() -> [i8; 2]
    ensures { result ≡ types.STEPS }
{
    STEPS
}

pub fn flags() -> [bool; 4]
    ensures { result ≡ types.FLAGS }
{
    FLAGS
}

pub fn primes() -> [u32; 3]
    ensures { result ≡ specs.primes }
{
    PRIMES
}
