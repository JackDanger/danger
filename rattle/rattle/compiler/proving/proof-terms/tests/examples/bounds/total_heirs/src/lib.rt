// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An inherited default keeps what the impl's other methods keep.

use total_defaults::{Ones, Peek, Source, peeked, second};

#[derive(Drop)]
pub struct Through<S>(S);

impl<S: Source> Source for Through<S> {
    #[total]
    fn next(&mut self) -> u8 {
        self.0.next()
    }

    #[total]
    fn last(&self) -> u8 {
        self.0.last()
    }
}

impl<S: Source> Peek for Through<S> {}

#[total]
pub fn wrapped() -> (u8, usize) {
    let mut source = Through(Through(Ones));
    (second(&mut source), peeked(&source))
}

#[derive(Drop)]
pub struct Endless;

impl Source for Endless {
    #[never_panics]
    fn next(&mut self) -> u8 {
        loop {}
    }

    #[never_panics]
    fn last(&self) -> u8 {
        0
    }
}

#[never_panics]
pub fn calm() -> u8 {
    second(&mut Endless)
}

#[derive(Drop)]
pub struct Wild;

impl Source for Wild {
    fn next(&mut self) -> u8 {
        self.skip()
    }

    fn last(&self) -> u8 {
        0
    }
}

impl Peek for Wild {}

pub fn wild() -> usize {
    peeked(&Wild)
}

/// One of its methods calls another, and so reaches the inherited ones too.
#[derive(Drop)]
pub struct Same;

impl Source for Same {
    #[total]
    fn next(&mut self) -> u8 {
        self.last()
    }

    #[total]
    fn last(&self) -> u8 {
        0
    }
}

#[total]
pub fn same() -> u8 {
    second(&mut Same)
}
