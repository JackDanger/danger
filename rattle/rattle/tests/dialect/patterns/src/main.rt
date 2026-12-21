// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

mod slices;

#[derive(PartialEq)]
struct Loud(u8);

impl Drop for Loud {
    fn drop(&mut self) {
        print!("{} ", self.0);
    }
}

fn row() -> [Loud; 4] {
    [Loud(1), Loud(2), Loud(3), Loud(4)]
}

fn leaves_the_others() {
    let all = (Loud(0), row(), Loud(5));
    let (_, [first, _, ..], _) = all;
    drop(first);
    print!("then ");
}

fn from_a_temporary() {
    let [.., _, _last] = row();
    print!("then ");
}

fn from_an_inner_array() {
    let rows = [[Loud(1), Loud(2)], [Loud(3), Loud(4)]];
    let [[_, _second], _last] = rows;
}

fn before_an_assignment() {
    let mut pair;
    for first in [1, 3] {
        pair = [Loud(first), Loud(first + 1)];
        let [_, _second] = pair;
    }
}

fn first_present(items: &[Option<u8>]) -> u8 {
    match items {
        [] | [None, ..] => 0,
        [Some(first), ..] => *first,
    }
}

fn names_the_rest() {
    let [_first, _middle @ .., _last] = row();
    let [_, mut rest @ ..] = [5, 0, 7];
    let [front @ .., last] = &mut rest;
    *front = [*last - 1];
    print!("{rest:?} ");
}

fn gives_the_length() {
    let [_first, _second] = std::array::from_fn(|index| Loud(index as u8));
}

#[derive(PartialEq)]
struct Port(u8, u8, u8);

struct Named {
    number: u8,
    loud: Loud,
}

fn assigns_parts() {
    let (mut low, high, mut loud);
    _ = Loud(1);
    Port(low, .., high) = Port(7, 8, 9);
    [loud, _] = [Loud(3), Loud(2)];
    Named { loud, number: low } = Named { number: low + loud.0, loud: Loud(4) };
    _ = loud;
    print!("{low} {high} ");
}

const HOME: Option<Port> = Some(Port(1, 2, 3));

const SIGNATURE: &[u8; 2] = &[7, 8];

const NINE: Loud = Loud(9);

const MAGIC: [u8; 2] = [7, 8];

fn kind(port: Option<Port>, start: [u8; 2], length: usize) -> u8 {
    match (port, start, length) {
        (HOME, ..) => 1,
        (_, MAGIC, _) => 2,
        (.., 0) => 3,
        (.., 1..) => 4,
    }
}

fn compares_with_constants() {
    print!("{} ", kind(Some(Port(1, 2, 3)), MAGIC, 0));
    print!("{} ", kind(Some(Port(1, 2, 4)), [7, 8], 0));
    print!("{} ", kind(None, [7, 9], 0));
    print!("{} ", kind(None, [6, 8], usize::MAX));
    let loud = Loud(5);
    print!("{} {} ", matches!(&MAGIC, SIGNATURE), matches!(loud, NINE));
}

fn main() {
    slices::run();
    leaves_the_others();
    println!("others");
    from_a_temporary();
    println!("temporary");
    from_an_inner_array();
    println!("inner");
    before_an_assignment();
    println!("assigned");
    names_the_rest();
    println!("rest");
    gives_the_length();
    println!("length");
    assigns_parts();
    println!("parts");
    compares_with_constants();
    println!("constants");
    println!("{}", first_present(&[Some(1)]));
}
