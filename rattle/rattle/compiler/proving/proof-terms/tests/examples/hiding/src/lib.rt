// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Public structs with private fields.

use core::marker::Model;

/// Its value reads a private `&mut`'s last value, so its reader can't be hidden.
#[derive(Drop)]
pub struct Last<'a> {
    target: &'a mut u8,
}

impl<'a> Model for Last<'a> {
    ghost Value = { ℕ };
    ghost Last = { λ target. target.new };
}

#[total]
pub fn make<'a>(target: &'a mut u8) -> Last<'a>
    ensures { result ≡ target.new }
{
    Last { target }
}

#[derive(Clone, Copy)]
enum Mark {
    Blank,
    At((u8, usize)),
}

/// `../markers` copies this, with no view of what it holds.
#[derive(Clone, Copy)]
pub struct Marked<'a, T> {
    value: Option<T>,
    marks: [Mark; 2],
    label: &'a [u8],
}

fn look<T>(_it: &T) {}

fn ends_in_a_model(target: &mut u8) {
    look(&make(target));
    *target = 1;
}

#[derive(Drop)]
struct Chain<'a> {
    target: &'a mut u8,
    outer: Option<&'a Chain<'a>>,
}

fn ends_in_a_recursive_type(target: &mut u8) {
    look(&Chain { target, outer: None });
    *target = 1;
}

#[derive(Drop)]
pub struct Counted<'a> {
    pub target: &'a mut u8,
    count: u8,
}

pub fn counted<'a>(target: &'a mut u8) -> Counted<'a> {
    Counted { target, count: 0 }
}

/// Its reader goes through each `&mut`, though its value needs no last one.
#[derive(Drop)]
pub struct Targets<'a> {
    all: &'a [&'a mut u8],
}

impl<'a> Model for Targets<'a> {
    ghost Value = { ℕ };
    ghost Targets = { λ all. length all.now };
}

#[derive(Drop)]
enum Two<T> {
    Left(T),
    Right(T),
}

type Four<T> = Two<Two<Two<Two<T>>>>;
type Sixteen<T> = Four<Four<Four<Four<T>>>>;

/// No search goes down each of its 2^32 paths.
fn looks_at_a_huge_type(huge: Sixteen<Sixteen<&u8>>) {
    look(&huge);
}
