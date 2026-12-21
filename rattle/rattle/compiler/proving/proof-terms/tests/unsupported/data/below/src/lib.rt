// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the cases need from another crate.

use core::marker::Model;

pub struct Chain {
    pub shown: u8,
    next: Option<Box<Chain>>,
}

pub struct Modeled {
    pub shown: u8,
    hidden: u8,
}

impl Model for Modeled {
    ghost Value = { ℕ };
    ghost Modeled = { λ shown _. shown };
}

pub trait Source {
    type Item: Sync;
}

pub struct HoldsItem<T: Source>(T::Item);

struct Private {
    value: u8,
    ghost is_small: { value < 10 },
}

pub struct HoldsPrivate(Private);

pub const fn holds_private() -> HoldsPrivate {
    HoldsPrivate(Private { value: 1 })
}

pub struct HoldsReference(&'static u8);

pub const fn holds_reference(byte: &'static u8) -> HoldsReference {
    HoldsReference(byte)
}

pub struct Digit<T> {
    pub tag: T,
    pub value: u8,
    pub ghost is_small: { value < 10 },
}

pub struct HoldsDigit(Digit<u8>);

pub const fn holds_digit() -> HoldsDigit {
    HoldsDigit(Digit { tag: 1, value: 1 })
}

pub const fn name() -> &'static str {
    "name"
}

fn nothing() {}

pub static CODE: fn() = nothing;
pub static TABLE: [u8; 10_001] = [0; 10_001];

unsafe extern "Rattle" {
    #[total]
    pub safe fn ends();
}

pub mod ordered {
    unsafe extern "Rattle" {
        pub type Token;

        #[total]
        pub safe fn ends();
    }
}

pub mod beside {
    unsafe extern "Rattle" {
        pub type Token;

        #[total]
        pub safe fn ends();
    }
}

pub trait Curve {
    type Field: Copy;
}

#[derive(Clone, Copy)]
struct Point<C: Curve>(C::Field);

#[derive(Clone, Copy)]
pub struct Dot<C: Curve>(Point<C>);
