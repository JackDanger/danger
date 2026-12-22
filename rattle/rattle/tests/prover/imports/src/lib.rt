// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Imports for clauses.

ghost { from Prim.Native.Nat use suc, ◌<◌ };
ghost { use Rattle.core.specs.Traits.Cmp };
ghost { from Rattle.imports.specs.Sizes use IsSmall, ◌≈◌ };
ghost { from Rattle.imports.types use Red };

mod levels;
mod terms;

pub enum Light {
    Red,
    Green,
}

pub fn stop() -> Light
    ensures { result ≡ Red }
{
    Light::Red
}

fn next(n: u8) -> u8
    requires { IsSmall n }
    ensures { result ≈ suc n }
{
    prove! { IsSmall n };
    n + 1
}

pub fn sorted(items: &[u8])
    requires { Cmp.IsSorted Cmp.nat_cmp items.now }
{}

/// A body with a macro has them too.
pub fn checked(n: u8) -> u8 {
    assert!(n < 10);
    prove! { IsSmall n };
    next(n)
}

pub struct Small {
    value: u8,
    ghost is_small: { IsSmall value },
}

pub trait Measured {
    ghost { use Rattle.imports.specs.Sizes as sizes };

    ghost size: { ℕ } = { sizes.limit };
}

impl Measured for Light {
    ghost { from Rattle.imports.specs.Sizes use limit as bound };

    ghost size = { bound };
}

mod inner {
    ghost { from Rattle.imports.specs.Sizes use limit };

    fn largest() -> u8
        ensures { result ≈ limit }
    {
        10
    }

    /// A parameter hides an import.
    fn same(limit: u8) -> u8
        ensures { result ≈ limit }
    {
        limit
    }
}

pub mod with_instance {
    ghost { from Rattle.imports.specs.Limits use Fits };
    ghost { from Rattle.imports.specs use by_word };

    pub struct Shift {
        pub by: u8,
        pub ghost fits: { Fits by },
    }

    pub fn half(n: u8) -> Shift
        requires { Fits n }
        ensures { Fits result.by }
    {
        prove! { Fits (n / 2) };
        Shift { by: n / 2 }
    }
}

/// A caller needn't import it.
pub fn no_shift() -> with_instance::Shift {
    with_instance::half(0)
}

mod ordinary_names {
    ghost { from Rattle.imports.specs.Sizes use IsSmall as Gathered, IsSmall as Passed };
    ghost { from native.List use get_elem?, replicate, set };
    ghost { from std.List use map };
    ghost { from std.Option use none, some };

    fn first(items: &[u8], n: u8) -> u8
        requires { get_elem? items.now 0 ≡ some n }
        requires { Gathered n }
        ensures { Passed result }
    {
        n
    }
}

/// The specs pass this item on at a term.
mod passed_on {
    ghost { from Rattle.imports.specs use four };

    fn legs() -> u8
        ensures { result ≡ four }
    {
        4
    }
}
