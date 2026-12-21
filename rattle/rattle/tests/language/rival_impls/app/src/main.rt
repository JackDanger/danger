// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Impls whose headers overlap, and which a bound keeps apart. The status is the first check that
//! fails, or 0.

#![dialect(Rust)]

use lookup::{Items, Lookup, Wrapper};
use std::fmt::Display;
use std::ops::Add;

struct Listed;

struct Local;

struct Pair<T>(T);

impl Items for Listed {}

impl Items for Pair<u16> {}

impl Lookup for Local {
    fn look(&self) -> u8 {
        2
    }
}

impl Lookup for Pair<i32> {
    fn look(&self) -> u8 {
        4
    }
}

fn look<T: Lookup>(it: T) -> u8 {
    it.look()
}

fn returned() -> impl Lookup {
    Listed
}

trait Small {}

impl Small for u8 {}

trait Gives {
    type Out: Default;
}

impl<T: Small> Gives for Pair<T> {
    type Out = u8;
}

impl Gives for Pair<Local> {
    type Out = String;
}

fn given() -> <Pair<Local> as Gives>::Out {
    Default::default()
}

trait Name {
    fn name(&self) -> String;
}

impl<T: Display> Name for T {
    fn name(&self) -> String {
        self.to_string()
    }
}

impl Name for Pair<u8> {
    fn name(&self) -> String {
        self.0.wrapping_sub(2).to_string()
    }
}

impl Display for Box<Local> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str("boxed")
    }
}

trait Call {
    fn invoke(&self) -> u8;
}

impl<F: Fn() -> u8> Call for F {
    fn invoke(&self) -> u8 {
        self()
    }
}

impl Call for String {
    fn invoke(&self) -> u8 {
        6
    }
}

impl<A: Call, B: Call> Call for (A, B) {
    fn invoke(&self) -> u8 {
        self.0.invoke() + self.1.invoke()
    }
}

trait Depth {
    fn depth(&self) -> u8;
}

impl Depth for Listed {
    fn depth(&self) -> u8 {
        0
    }
}

impl<T: Depth> Depth for (T, Local) {
    fn depth(&self) -> u8 {
        self.0.depth() + 1
    }
}

impl<T: Depth, U: Small> Depth for (T, U) {
    fn depth(&self) -> u8 {
        self.0.depth() + 10
    }
}

trait Far {
    fn depth(self) -> u8;
}

impl Far for &(Listed, Listed) {
    fn depth(self) -> u8 {
        99
    }
}

impl<T: Add<Output = T>> Add for Pair<T> {
    type Output = T;

    fn add(self, other: Self) -> T {
        self.0 + other.0
    }
}

impl Add<Pair<f32>> for Pair<f64> {
    type Output = u8;

    fn add(self, _: Pair<f32>) -> u8 {
        0
    }
}

fn doubled<T: Copy>(it: T) -> (Pair<T>, Pair<T>) {
    (Pair(it), Pair(it))
}

fn main() -> u8 {
    let halves = doubled(1.5);
    let objects: [Box<dyn Lookup>; 2] = [Box::new(Listed), Box::new(Local)];
    let checks = [
        Listed.look() == 1 && Local.look() == 2 && Wrapper(0).look() == 3,
        look(Listed) == 1 && look(Local) == 2 && returned().look() == 1,
        objects[0].look() == 1 && objects[1].look() == 2,
        // Both impls may fit, so the number gets its default type.
        look(Pair(0)) == 4 && look(Pair(0u16)) == 1,
        given().is_empty() && <Pair<u8> as Gives>::Out::default() == 0,
        // Here the blanket impl is ruled out, so the other one decides the number's type.
        Pair(1).name() == "255" && 7.name() == "7",
        Box::new(Local).name() == "boxed" && Box::new(8).name() == "8",
        (|| 5).invoke() == 5 && (|| 1, String::new()).invoke() == 7,
        (((Listed, Local), 0u8), Local).depth() == 12,
        (Listed, Listed).depth() == 99,
        // These two headers don't overlap, though each number alone fits both.
        halves.0 + halves.1 == 3.0,
    ];

    for index in 0..checks.len() {
        if !checks[index] {
            return index as u8 + 1;
        }
    }
    0
}
