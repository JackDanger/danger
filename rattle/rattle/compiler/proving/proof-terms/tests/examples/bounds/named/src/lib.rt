// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `total_if` or a `panics_only_if` names what a mark would say of the function's bounds.

pub trait Weigh {
    fn weight(&self) -> u8;
}

impl Weigh for u8 {
    #[total]
    fn weight(&self) -> u8 {
        *self
    }
}

#[total]
fn is_light<T: Weigh + PartialEq>(one: &T, other: &T) -> bool {
    one.eq(other) || one.weight() == 0
}

pub fn share<T: PartialEq + Weigh>(it: &T, count: u8) -> u8
    total_if { bounds-end }
    panics_only_if { (count ≡ 0) ⊎ bounds-panic }
{
    if count == 0 {
        panic!();
    }
    if is_light(it, it) { 0 } else { it.weight() / count }
}

pub fn share_again<T: Weigh + PartialEq>(it: &T, count: u8) -> u8
    total_if { (count < 9) × bounds-end }
    panics_only_if { bounds-panic ⊎ (count < 2) }
{
    share(it, count)
}

#[total]
pub fn halve<T: Weigh + PartialEq>(it: &T) -> u8 {
    share(it, 2)
}

#[total]
pub fn halve_a_byte(byte: u8) -> u8 {
    share_again(&byte, 2)
}

pub fn share_a_byte(byte: &u8, count: u8) -> u8
    panics_only_if { count ≡ 0 }
{
    share(byte, count)
}

fn weigh<T: Weigh>(it: &T) -> u8
    total_if { bounds-end }
    panics_only_if { bounds-panic }
{
    it.weight()
}

pub fn by_name(byte: Option<&u8>) -> Option<u8> {
    byte.map(weigh)
}

pub trait Split {
    fn split(&self, count: u8) -> u8;
}

pub struct Load<T>(T);

impl<T: Weigh> Split for Load<T> {
    fn split(&self, count: u8) -> u8
        total_if { bounds-end }
        panics_only_if { (count ≡ 0) ⊎ bounds-panic }
    {
        if count == 0 {
            panic!();
        }
        self.0.weight() / count
    }
}

#[total]
pub fn halve_a_load(load: &Load<u8>) -> u8 {
    load.split(2)
}
