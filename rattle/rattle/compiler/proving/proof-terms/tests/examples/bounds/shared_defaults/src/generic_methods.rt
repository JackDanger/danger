// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A method's own arguments come after its impl's witness.

#[derive(Clone, Copy)]
pub struct A;

pub trait G {
    fn side(&self) -> u8;

    fn pass<T>(&self, t: T) -> T {
        t
    }

    fn run<F: Fn(u8) -> u8 + Drop>(&self, f: F) -> u8 {
        self.side()
    }
}

impl G for A {
    fn side(&self) -> u8 {
        3
    }
}

pub fn any<T: G>(t: &T) -> u8 {
    t.pass(3u8) & t.run(|x| x)
}

pub fn run() -> u8 {
    any(&A) & A.pass(3u8) & A.run(|x| x)
}
