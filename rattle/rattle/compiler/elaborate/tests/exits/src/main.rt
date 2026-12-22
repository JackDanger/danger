// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each function has enough exits or arms that its drops are shared or moved.
//!
//! Don't regenerate `expected.txt` with the compiler that it tests.

#![dialect(Rust)]

struct Loud(u8);

impl Drop for Loud {
    fn drop(&mut self) { print!("{} ", self.0) }
}

impl Loud {
    fn twin(&self) -> Loud { Loud(self.0 | 64) }
}

type Four = (Loud, Loud, Loud, Loud);

struct Wide(Four, Four, Four, Four);

fn four(first: u8) -> Four { (Loud(first), Loud(first | 1), Loud(first | 2), Loud(first | 3)) }

fn wide() -> Wide { Wide(four(16), four(20), four(24), four(28)) }

fn step(number: u8, last: u8) -> Result<Loud, u8> {
    if number == last { Err(number) } else { Ok(Loud(number)) }
}

/// Fields are moved between the exits, and operands wait among temporaries.
fn returns(all: Wide, last: u8) -> Result<Loud, u8> {
    let first = step(0, last)?;
    drop((all.0.0, all.1.1));
    let second = step(1, last)?;
    drop((first, all.2.2, all.3.3));
    drop((step(2, last)?.twin(), step(3, last)?.twin(), step(4, last)?.twin(), step(5, last)?));
    Ok(second)
}

/// One scope's exits have three targets.
fn jumps(last: u8) {
    let _outer = Loud(0);
    for turn in 1..3 {
        let all = wide();
        let _kept = (all.0.0, all.1.0, all.2.0, all.3.0);
        if last == 0 { continue }
        if last == 1 { break }
        if last == 2 { continue }
        if last == 3 { return }
        let _inner = Loud(turn);
        if last == 4 { continue }
        if last == 5 { continue }
        if last == 6 { continue }
        if last == 7 { continue }
    }
}

enum Many {
    A(Loud, Loud), B(Loud, Loud), C(Loud, Loud), D(Loud, Loud, Loud), E(Loud, Loud, Loud),
    F(Loud, Loud, Loud), Array([Loud; 2]), Whole(Loud),
}

fn many(which: u8) -> Many {
    match which {
        0 => Many::A(Loud(1), Loud(2)),
        1 => Many::E(Loud(3), Loud(4), Loud(5)),
        _ => Many::Whole(Loud(6)),
    }
}

fn arms(it: Many) -> Option<Loud> {
    let taken = match it {
        Many::A(x, _) => x,
        Many::B(x, _) | Many::C(_, x) | Many::D(x, ..) => x,
        Many::E(_, x, _) | Many::F(.., x) => x.twin(),
        _ => Loud(7),
    };
    Some(taken)
}

/// The array's first element is in a variable of its own until `x` takes it.
fn element(it: Many) -> Loud {
    match it {
        Many::Array([x, _]) => x,
        Many::A(x, _) | Many::B(x, _) | Many::C(x, _) | Many::Whole(x) => x,
        Many::D(x, ..) | Many::E(x, ..) | Many::F(x, ..) => x,
    }
}

fn main() {
    for last in 0..7 {
        let failed = returns(wide(), last).err();
        println!("{}", failed.unwrap_or(9));
    }
    for last in 0..9 {
        jumps(last);
        println!("jumped");
    }
    for which in 0..3 {
        println!("{}", arms(many(which)).is_some());
    }
    element(Many::Array([Loud(8), Loud(9)]));
    println!("done");
}
