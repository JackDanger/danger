// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a caller knows of a derived `Debug`. The crate has no mark.

use core::marker::Model;
use std::fmt::Debug;

/// The private field comes first in the source, and last among the fields.
#[derive(Debug, Drop)]
pub struct Point {
    x: bool,
    pub y: (),
}

#[derive(Debug, Drop)]
pub enum Shape<T> {
    Dot,
    Circle(T),
    Line { from: Point, name: String },
    Unstated((u8, u8)),
}

#[derive(Debug, Drop)]
pub struct Small {
    value: u8,
    ghost is_small: { value < 200 },
}

#[derive(Debug, Drop)]
pub struct AtLevel<'a, level l, T> where logic l {
    r#type: &'a T,
}

#[total]
pub fn ends(point: &Point, small: &Small, at_level: &AtLevel<'_, u8>) -> String {
    format!("{point:#?} {small:?} {at_level:?} {:?}", Shape::Circle(1u8))
}

pub fn dot() -> String
    ensures { result ≡ [ 68, 111, 116 ] }
{
    format!("{:?}", Shape::<u8>::Dot)
}

/// `Point { x: true, y: () }`
pub fn point() -> String
    ensures {
        result ≡ [ 80, 111, 105, 110, 116, 32, 123, 32, 120, 58, 32, 116, 114, 117, 101 ]
          ++ [ 44, 32, 121, 58, 32, 40, 41, 32, 125 ]
    }
{
    format!("{:?}", Point { x: true, y: () })
}

/// `Circle(())`
pub fn circle() -> String
    ensures { result ≡ [ 67, 105, 114, 99, 108, 101, 40, 40, 41, 41 ] }
{
    format!("{:?}", Shape::Circle(()))
}

// ---- These say nothing, and have no goal.

#[derive(Debug, Drop)]
pub enum Chain {
    Link(u8, Box<Chain>),
    End,
}

#[derive(Debug, Drop)]
pub struct Knot<'a> {
    next: Option<&'a Knot<'a>>,
}

#[derive(Debug, Drop)]
pub struct Sum {
    low: u8,
    high: u8,
}

impl Model for Sum {
    ghost Value = { ℕ };
    ghost Sum = { λ low high. low + high };
}

#[derive(Debug, Drop)]
pub struct Holder<'a> {
    chain: Chain,
    knot: Knot<'a>,
    sum: Sum,
    hidden: &'a dyn Debug,
}

/// Its `fmt` isn't total, since a supertrait's or an associated type's may not end.
pub mod unending {
    use std::fmt::{self, Debug, Formatter};

    #[derive(Drop)]
    pub struct Loops;

    impl Debug for Loops {
        fn fmt(&self, _f: &mut Formatter<'_>) -> fmt::Result {
            loop {}
        }
    }

    pub trait Above: Debug {}

    impl Above for Loops {}

    pub trait Holds {
        type Part: Debug;
    }

    impl Holds for u8 {
        type Part = Loops;
    }

    #[derive(Drop)]
    pub struct ByAbove<T>(T);

    impl<T: Above> Debug for ByAbove<T> {
        #[total]
        fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
            Debug::fmt(&self.0, f)
        }
    }

    #[derive(Drop)]
    pub struct ByPart<T>(T);

    impl<T: Holds> Debug for ByPart<T> {
        #[total]
        fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
            f.write_str("part")
        }
    }

    #[derive(Debug, Drop)]
    pub struct First(ByAbove<Loops>);

    #[derive(Debug, Drop)]
    pub struct Second(ByPart<u8>);
}

/// Only `std`'s derive gets members.
pub mod imitated {
    pub mod fmt {
        pub use std::fmt::{Debug, Formatter, Result};

        pub mod derived {
            use std::fmt::{Formatter, Result};

            pub fn first<T>(_f: &mut Formatter<'_>, _name: &str, _label: &str, _value: &T) -> Result {
                Ok(())
            }

            pub fn last(so_far: Result, _f: &mut Formatter<'_>, _is_named: bool) -> Result {
                so_far
            }
        }
    }

    macro_rules! Debug {
        derive() ($item:item) => { builtin # derive_debug $crate::imitated::fmt };
    }

    #[derive(Debug, Drop)]
    pub struct Silent(pub u8);
}

pub mod shadowing {
    pub const __result: u8 = 0;

    #[derive(Debug, Drop)]
    pub struct Pair(pub u8, pub u8);
}

mod names {
    use std::fmt::{self, Debug, Formatter};

    pub impl Debug for u16 as Secret {
        fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
            f.write_str("?")
        }
    }
}

pub mod overriding {
    use super::names::Secret;

    #[derive(Debug, Drop)]
    pub struct Pin(pub u16);
}
