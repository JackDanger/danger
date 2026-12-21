// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Renaming registers.

ghost { from Rattle.low_func.specs.Named use Names4 };

use crate::target::Machine;
use machine::{Reg, Vreg};
use wide_low::{Loc, Term};

/// The most registers that one operation of any processor may name, read or written.
pub const MAX_NAMES: usize = 4;

/// `from[k]` becomes `to[k]` for each k below `len`, and any other number stays.
#[derive(Clone, Copy)]
pub struct Names {
    from: [u32; MAX_NAMES],
    to: [u32; MAX_NAMES],
    len: usize,
}

#[derive(Drop)]
pub struct Renaming {
    gprs: Names,
    xmms: Names,
}

impl Renaming {
    pub fn new() -> Renaming
        ensures { Names4 result }
    {
        let names = Names {
            from: [0; MAX_NAMES],
            to: [0; MAX_NAMES],
            len: 0,
        };
        Renaming {
            gprs: names,
            xmms: names,
        }
    }

    /// Renames `from` to `to`, a register of the same class, unless it already has a new name.
    pub fn add(&mut self, from: Loc, to: Loc)
        requires { Names4 self.old }
        ensures { Names4 self.new }
    {
        match from {
            Loc::Gpr { reg } => {
                if let Loc::Gpr { reg: new } = to {
                    self.gprs.add_name(reg.n, new.n)
                }
            }
            Loc::Xmm { xmm } => {
                if let Loc::Xmm { xmm: new } = to {
                    self.xmms.add_name(xmm.n, new.n)
                }
            }
            Loc::In { .. } | Loc::Out { .. } => {}
        }
    }

    pub fn gpr(&self, reg: Reg) -> Reg
        requires { Names4 self.now }
    {
        Reg {
            n: self.gprs.number(reg.n),
        }
    }

    pub fn vector(&self, xmm: Vreg) -> Vreg
        requires { Names4 self.now }
    {
        Vreg {
            n: self.xmms.number(xmm.n),
        }
    }
}

pub fn term<M: Machine>(names: &Renaming, named: &Term<M::Cond>) -> Term<M::Cond>
    requires { Names4 names.now }
{
    match *named {
        Term::Jmp { to } => Term::Jmp { to },
        Term::Jcc { cond, yes, no } => Term::Jcc { cond, yes, no },
        Term::JccEither {
            first,
            second,
            yes,
            no,
        } => Term::JccEither {
            first,
            second,
            yes,
            no,
        },
        Term::Table {
            index,
            base,
            target,
            cases,
        } => Term::Table {
            index: names.gpr(index),
            base: names.gpr(base),
            target: names.gpr(target),
            cases,
        },
        Term::Ret => Term::Ret,
        Term::Trap => Term::Trap,
    }
}

impl Names {
    fn has(&self, from: u32) -> bool
        requires { self.now.len ≤ 4 }
    {
        for k in 0..self.len {
            if self.from[k] == from {
                return true;
            }
        }
        false
    }

    fn add_name(&mut self, from: u32, to: u32)
        requires { self.old.len ≤ 4 }
        ensures { self.new.len ≤ 4 }
    {
        if !self.has(from) && self.len < MAX_NAMES {
            self.from[self.len] = from;
            self.to[self.len] = to;
            self.len += 1;
        }
    }

    fn number(&self, n: u32) -> u32
        requires { self.now.len ≤ 4 }
    {
        for k in 0..self.len {
            if self.from[k] == n {
                return self.to[k];
            }
        }
        n
    }
}
