// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the walk knows of each register, and the log that restores it on the way up the dominator
//! tree.

ghost { from Rattle.mid.specs.TheConstants use INSTS, REGS };
ghost { from Rattle.mid.types use Operand };
ghost { from Rattle.simplify.specs.Walk.Known use Ordered, k_of };
ghost {
  from Rattle.simplify.specs.Walk.Values use
    DefIs, InTable, KnownIs, Named, Narrowed, Resolved, Undone, ValuesOk, Wrote, any_known,
    class_at, log_at
};
ghost { from RattleLemmas.Tests use Passes as T };

use crate::link::Link;
use crate::values::known;
use crate::values::known::Known;
use ids::{Class, Label};
use mid::{Addr, BLOCKS, Base, Func, INSTS, Index, Inst, Operand, REGS, Reg};
use mid_func::operand::{reg, same};

pub const UNDOS: usize = wide_limits::UNDONE_FACTS;

#[derive(Clone, Copy)]
pub struct Undo {
    pub reg: Reg,
    pub was: Known,
}

#[derive(Drop)]
pub struct Values {
    /// The output register that replaces each input register.
    pub names: [Reg; REGS],
    pub known: [Known; REGS],
    /// The row of the output that writes the register.
    pub writer: [Link; REGS],
    /// The block that writes the register.
    pub home: [Label; REGS],
    /// What restores the facts that the dominators of the current block narrowed.
    pub log: [Undo; UNDOS],
    pub nlog: usize,
    /// The length of the log after the ancestor at each depth of the dominator tree.
    pub log_at_depth: [usize; BLOCKS],
    /// A later walk may want what tests tell of an extension.
    pub keeps_extensions: bool,
}

impl Values {
    /// Adds `k` to what is known of the operand, in the code that this point dominates.
    pub fn narrow(&mut self, operand: Operand, k: Known)
        requires { ValuesOk self.old × InTable operand }
        ensures { Narrowed self.old self.new operand k }
    {
        let Operand::Reg { reg } = operand else {
            return;
        };
        let was = self.known[reg.id as usize];
        if self.nlog < UNDOS && !was.within(k) {
            self.log[self.nlog] = Undo { reg, was };
            self.nlog += 1;
            self.known[reg.id as usize] = was.meet(k);
        }
    }

    /// Puts the register on the log, and changes nothing that is known. What the log holds is in
    /// scope, so that the walk of the blocks below can tell that the register still stands.
    pub fn keep(&mut self, operand: Operand)
        requires { ValuesOk self.old × InTable operand }
        ensures { Narrowed self.old self.new operand any_known }
    {
        let Operand::Reg { reg } = operand else {
            return;
        };
        if self.nlog < UNDOS {
            let was = self.known[reg.id as usize];
            self.log[self.nlog] = Undo { reg, was };
            self.nlog += 1;
        }
    }

    /// Whether row `at` of the log holds the operand's register.
    pub fn is_kept(&self, at: usize, operand: Operand) -> bool
        requires { ValuesOk self.now }
        ensures {
            T result → (at < self.now.nlog) × (Operand.Reg (log_at self.now at).reg ≡ operand)
        }
    {
        if at >= self.nlog {
            return false;
        }
        let undo = self.log[at];
        same(reg(undo.reg), operand)
    }

    pub fn undo_to(&mut self, mark: usize)
        requires { ValuesOk self.old × (mark ≤ self.old.nlog) }
        ensures { Undone self.old self.new mark }
    {
        while self.nlog > mark {
            self.nlog -= 1;
            let undo = &self.log[self.nlog];
            self.known[undo.reg.id as usize] = undo.was;
        }
    }

    /// Records the row of the output that writes `dst`, its block and what is known of it.
    pub fn wrote(&mut self, dst: Reg, row: u32, k: Known, block: Label)
        requires { ValuesOk self.old × (dst.id < REGS) × (row < INSTS) × Ordered (k_of k) }
        ensures { Wrote self.old self.new dst row k block }
    {
        self.writer[dst.id as usize] = Link::Row { row };
        self.known[dst.id as usize] = k;
        self.home[dst.id as usize] = block;
    }

    /// Makes `holder` the output register that replaces `dst` from here on.
    pub fn named(&mut self, dst: Reg, holder: Reg)
        requires { ValuesOk self.old × (dst.id < REGS) }
        ensures { Named self.old self.new dst holder }
    {
        self.names[dst.id as usize] = holder;
    }

    pub fn known_of(&self, operand: Operand) -> Known
        requires { InTable operand }
        ensures { KnownIs result self.now operand }
    {
        match operand {
            Operand::Reg { reg } => self.known[reg.id as usize],
            Operand::Imm { bits } => known::exactly(bits),
        }
    }
}

pub fn class(out: &Func, reg: Reg) -> Class
    requires { reg.id < REGS }
    ensures { result ≡ class_at out.now reg.id }
{
    out.classes[reg.id as usize]
}

/// Returns an immediate if the operand is a general register with a known value.
pub fn resolved(out: &Func, v: &Values, operand: Operand) -> Operand
    requires { InTable operand }
    ensures { Resolved result v.now operand }
{
    let Operand::Reg { reg } = operand else {
        return operand;
    };
    let k = v.known_of(operand);
    if k.is_exact() && class(out, reg) == Class::Int {
        Operand::Imm { bits: k.lo }
    } else {
        operand
    }
}

/// The instruction that wrote the operand. `Nop`, which no rule matches, if there is none.
pub fn def(out: &Func, v: &Values, operand: Operand) -> Inst
    requires { ValuesOk v.now × InTable operand }
    ensures { DefIs result out.now v.now operand }
{
    if let Operand::Reg { reg } = operand {
        if let Link::Row { row } = v.writer[reg.id as usize] {
            return out.insts[row as usize];
        }
    }
    Inst::Nop
}

/// As `def`, for a search on which nothing rests.
pub fn writer_of(out: &Func, v: &Values, operand: Operand) -> Inst {
    let Operand::Reg { reg } = operand else {
        return Inst::Nop;
    };
    let link = v.writer[reg.id as usize % REGS];
    match link {
        Link::Row { row } => out.insts[row as usize % INSTS],
        Link::End => Inst::Nop,
    }
}

/// Whether a load whose address names `x` wrote the operand.
pub fn is_loaded_at(out: &Func, v: &Values, operand: Operand, x: Operand) -> bool {
    let Operand::Reg { reg: loaded } = operand else {
        return false;
    };
    let link = v.writer[loaded.id as usize % REGS];
    let Link::Row { row } = link else {
        return false;
    };
    let inst = out.insts[row as usize % INSTS];
    match inst {
        Inst::Load { addr, .. } => names(addr, x),
        _ => false,
    }
}

/// Whether an operation on lanes wrote the operand.
pub fn is_of_lanes(out: &Func, v: &Values, operand: Operand) -> bool {
    let Operand::Reg { reg: word } = operand else {
        return false;
    };
    let link = v.writer[word.id as usize % REGS];
    let Link::Row { row } = link else {
        return false;
    };
    let inst = out.insts[row as usize % INSTS];
    match inst {
        Inst::Lanes { .. } => true,
        _ => false,
    }
}

fn names(addr: Addr, x: Operand) -> bool {
    if let Base::Reg { reg: base } = addr.base {
        if same(reg(base), x) {
            return true;
        }
    }
    match addr.index {
        Index::Scaled { reg: index, .. } => same(reg(index), x),
        Index::None => false,
    }
}
