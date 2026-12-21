// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! If a `dyn` lists two call traits, a pointer to it has each one with that trait's own signature.

type Row = [u64; 8];

struct Overloaded;

impl<'a> Fn<(&'a u8,)> for Overloaded {
    type Output = Row;

    fn call(&self, (it,): (&'a u8,)) -> Row {
        [*it as u64; 8]
    }
}

impl<'a> Fn<(&'a u64,)> for Overloaded {
    type Output = u8;

    fn call(&self, _: (&'a u64,)) -> u8 {
        1
    }
}

impl Fn<(u64,)> for Overloaded {
    type Output = u8;

    fn call(&self, _: (u64,)) -> u8 {
        2
    }
}

trait BesideMut: FnMut(&u64) -> u8 + Fn(&u8) -> Row {}

trait BesideShared: Fn(&u64) -> u8 + FnOnce(&u8) -> Row {}

trait BesideByValue: FnMut(u64) -> u8 + Fn(&u8) -> Row {}

impl BesideMut for Overloaded {}

impl BesideShared for Overloaded {}

impl BesideByValue for Overloaded {}

fn run<F: Fn(&u8) -> Row>(fill: F) -> Row {
    fill(&7)
}

fn run_once<F: FnOnce(&u8) -> Row>(fill: F) -> Row {
    fill(&7)
}

pub fn check() {
    let boxed: Box<dyn BesideMut> = Box::new(Overloaded);
    assert_eq!(run(boxed), [7; 8]);

    let once: Box<dyn BesideShared> = Box::new(Overloaded);
    assert_eq!(run_once(once), [7; 8]);

    let lent: &dyn BesideByValue = &Overloaded;
    assert_eq!(run(lent), [7; 8]);
}
