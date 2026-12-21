// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Function pointers that are called by the names of the closures' methods.

use core::marker::Unconditional;

fn double(x: u8) -> u8 {
    x.wrapping_mul(2)
}

fn first(pair: &(u8, u8)) -> &u8 {
    &pair.0
}

fn bump(counter: &mut u8, by: u8) {
    *counter = counter.wrapping_add(by);
}

fn doubling() -> impl Fn(u8) -> u8 + Drop {
    double as fn(u8) -> u8
}

fn each_way(mut run: fn(u8) -> u8) -> u8
where
    fn(u8) -> u8: Unconditional,
{
    let once = Fn::call(&run, (1,));
    let twice = FnMut::call_mut(&mut run, (once,));
    FnOnce::call_once(run, (twice,))
}

fn lends(run: fn(&(u8, u8)) -> &u8, pair: (u8, u8)) -> u8
where
    fn(&(u8, u8)) -> &u8: Unconditional,
{
    *Fn::call(&run, (&pair,))
}

fn changes(run: fn(&mut u8, u8)) -> u8
where
    fn(&mut u8, u8): Unconditional,
{
    let mut counter = 10;
    Fn::call(&run, (&mut counter, 5));
    counter
}

/// The caller picks the contract, and the call has it.
fn as_picked(run: fn(u8) -> u8) -> u8
    requires { run-fn.pre run 3 }
    ensures { run-fn.post run 3 result }
{
    Fn::call(&run, (3,))
}

fn main() -> u8 {
    doubling()(0)
        .wrapping_add(as_picked(double))
        .wrapping_add(each_way(double))
        .wrapping_add(lends(first, (13, 1)))
        .wrapping_add(changes(bump))
}
