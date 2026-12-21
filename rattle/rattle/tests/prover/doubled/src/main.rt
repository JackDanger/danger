// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Items that share a name, or whose names are like the compiler's, are proved as any others are.

use core::future::Future;

#[total]
fn closure(byte: u8) -> closure
    ensures { result.byte ≡ byte }
{
    closure { byte }
}

#[derive(Clone, Drop, PartialEq)]
struct closure {
    byte: u8,
}

type block = u8;

async fn block(byte: block) -> u8 {
    let same = || byte;
    same()
}

pub trait Gives {
    type closure<'a>: Copy;

    fn block(&self) -> impl Copy;
}

pub trait Returns {
    fn closure(&self) -> impl Copy;
}

pub fn through_families<'a, G: Gives + Returns>(it: &G, given: G::closure<'a>) -> G::closure<'a> {
    let _results = (it.closure(), it.block());
    given
}

mod later {
    pub async fn one() -> u8 {
        1
    }
}

pub fn later<F: Fn() + Unconditional>(_call: &F) -> impl Future<Output = u8> + Drop {
    later::one()
}

pub fn nested<F: Fn() + Unconditional>(_call: &F) -> impl Future<Output = u8> + Drop {
    async fn one() -> u8 {
        1
    }
    one()
}

pub fn own<F: Fn() + Unconditional>(_call: &F) -> impl Future<Output = u8> + Drop {
    async { 1 }
}

mod _async {
    #[derive(Drop)]
    pub struct block;
}

impl _async::block {
    fn sum(first: &u8, second: &u8) -> u8 {
        let (one, other) = (|| *first, || *second);
        one().wrapping_add(other())
    }
}

fn main() -> u8
    ensures { result ≡ 7 }
{
    let _unpolled = block(_async::block::sum(&1, &2));
    closure(7).byte
}
