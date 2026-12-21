// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Questions about a location, and its row in a table of locations.

ghost {
  from Rattle.equation_func.specs.Views use
    LimitsFit, SlotIs, is_vector, is_virtual, number_of, same_loc, slots, within_is
};

use wide_low::Loc;

pub const SLOTS: usize = 2 * wide_limits::REGISTERS;

/// The check takes no function with more words of arguments on the stack, in or out.
pub const MAX_WORDS: u32 = ids::MAX_WORDS as u32;

/// The check takes no function with more registers in a file.
const MAX_REGS: u32 = SLOTS as u32 / 2 - MAX_WORDS;

/// How many locations of each kind a function has.
#[derive(Drop)]
pub struct Limits {
    pub gprs: u32,
    pub xmms: u32,
    pub ins: u32,
    pub outs: u32,
}

impl Limits {
    pub fn fit(&self) -> bool
        ensures { result ≡ true → LimitsFit self.now }
    {
        self.gprs <= MAX_REGS
            && self.xmms <= MAX_REGS
            && self.ins <= MAX_WORDS
            && self.outs <= MAX_WORDS
    }

    pub fn within(&self, loc: Loc) -> bool
        ensures { within_is result self.now loc }
    {
        match loc {
            Loc::Gpr { reg } => reg.n < self.gprs,
            Loc::Xmm { xmm } => xmm.n < self.xmms,
            Loc::In { nth } => nth < self.ins,
            Loc::Out { nth } => nth < self.outs,
        }
    }
}

/// Within limits that fit, each location has its own, below `SLOTS`.
pub fn number(loc: Loc) -> usize
    ensures { result ≡ number_of loc }
{
    match loc {
        Loc::Gpr { reg } => 2 * reg.n as usize,
        Loc::Xmm { xmm } => 2 * xmm.n as usize + 1,
        Loc::In { nth } => 2 * MAX_REGS as usize + nth as usize,
        Loc::Out { nth } => 2 * MAX_REGS as usize + MAX_WORDS as usize + nth as usize,
    }
}

/// The location's row in a table of locations.
pub fn slot(loc: Loc) -> usize
    requires { number_of loc < slots }
    ensures { SlotIs result loc }
{
    number(loc)
}

pub fn same(a: Loc, b: Loc) -> bool
    ensures { same_loc result a b }
{
    match a {
        Loc::Gpr { reg } => match b {
            Loc::Gpr { reg: reg2 } => reg.n == reg2.n,
            _ => false,
        },
        Loc::Xmm { xmm } => match b {
            Loc::Xmm { xmm: xmm2 } => xmm.n == xmm2.n,
            _ => false,
        },
        Loc::In { nth } => match b {
            Loc::In { nth: nth2 } => nth == nth2,
            _ => false,
        },
        Loc::Out { nth } => match b {
            Loc::Out { nth: nth2 } => nth == nth2,
            _ => false,
        },
    }
}

/// Registers from `first` up are virtual.
pub fn is_virtual(loc: Loc, first: u32) -> bool
    ensures { result ≡ is_virtual first loc }
{
    match loc {
        Loc::Gpr { reg } => reg.n >= first,
        Loc::Xmm { xmm } => xmm.n >= first,
        Loc::In { .. } | Loc::Out { .. } => false,
    }
}

/// Whether the location holds 128 bits, and not a word.
pub fn is_vector(loc: Loc) -> bool
    ensures { result ≡ is_vector loc }
{
    match loc {
        Loc::Xmm { .. } => true,
        Loc::Gpr { .. } | Loc::In { .. } | Loc::Out { .. } => false,
    }
}
