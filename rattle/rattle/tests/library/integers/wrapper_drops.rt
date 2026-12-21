// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `Wrapping` and `Saturating` can hold anything, and drop what they hold.

#![dialect(Rust)]

use std::mem::needs_drop;
use std::num::{Saturating, Wrapping};

trait Enclose {
    type Inside;

    fn enclose(inside: Self::Inside) -> Self;
}

impl<Held> Enclose for Wrapping<Held> {
    type Inside = Held;

    fn enclose(inside: Held) -> Self {
        Wrapping(inside)
    }
}

impl<Held> Enclose for Saturating<Held> {
    type Inside = Held;

    fn enclose(inside: Held) -> Self {
        Saturating(inside)
    }
}

struct Candle(&'static str);

impl Drop for Candle {
    fn drop(&mut self) {
        println!("{} goes out", self.0);
    }
}

fn leave_behind<Near, Far>(_near: Saturating<Near>, _far: Wrapping<Far>) {
    println!("leaving");
}

fn main() {
    let around = Wrapping::enclose(250u8) + Wrapping::enclose(9);
    let stopped = Saturating::enclose(-120i8) - Saturating::enclose(30);
    println!("{around} {stopped}");

    leave_behind(Saturating(Candle("red")), Wrapping(Candle("blue")));
    println!("left");

    let kept = {
        let Saturating(candle) = Saturating::enclose(Candle("white"));
        candle
    };
    println!("{} still burns", kept.0);

    println!(
        "{} {} {} {}",
        needs_drop::<Wrapping<i64>>(),
        needs_drop::<Saturating<u16>>(),
        needs_drop::<Wrapping<Candle>>(),
        needs_drop::<Saturating<Candle>>()
    );
}
