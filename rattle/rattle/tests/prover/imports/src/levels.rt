// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An import gives levels to its module.

ghost { from Rattle.imports.specs.Levels {1} use Fits as FitsOne };

fn closed()
    requires { FitsOne (Type 0) }
{
}

pub trait Pool<level m> {
    ghost { use Rattle.imports.specs.Levels {m + 1} as above };

    fn take(&self)
        requires { above.Fits (Type m) };
}

pub struct Held<level m>(u8);

impl<level m> Held<m> {
    ghost { from Rattle.imports.specs.Levels {m + 1} use Fits };

    pub fn get(&self) -> u8
        requires { Fits (Type m) }
    {
        assert!(self.0 > 0);
        prove! { Fits (Type m) };
        self.0
    }
}

macro_rules! member {
    ($name:ident) => {
        pub fn $name(&self)
            requires { FitsZero ℕ }
        {
        }
    };
}

/// A macro among the members leaves each import there once.
impl<level m> Held<m> {
    ghost { from Rattle.imports.specs.Levels {m + 1} use Fits };
    ghost { from Rattle.imports.specs.Levels {0} use Fits as FitsZero };

    member!(written);

    pub fn beside(&self)
        requires { Fits (Type m) }
    {
    }
}

pub struct Counter<level l>
where
    l >= 1,
    logic l
{
    pub count: u8,
}

/// Its `Value` names the logic's level only through the import.
impl<level l> core::marker::Model for Counter<l>
where
    l >= 1,
    logic l
{
    ghost { from Rattle.imports.specs.Levels {l} use Count };

    ghost Value = { Count };
    ghost Counter = { λ count. count };
}

// No import starts here.
macro_rules! choose {
    ($ghost:expr) => {
        if $ghost { 1 } else { 2 }
    };
}

pub fn chosen() -> u8 {
    choose!(true)
}
