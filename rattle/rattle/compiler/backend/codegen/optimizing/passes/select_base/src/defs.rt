// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Looking back within the block: which instruction defined a register, and whether its inputs are
//! unchanged at the current instruction.

ghost { use Rattle.mid.specs.Graph as Mid };
ghost { use Rattle.mid.specs.Grown as MidGrown };
ghost { from Rattle.mid.specs.Shape use Shaped, line_reads, line_writes };
ghost { from Rattle.mid.specs.TheConstants use INSTS };
ghost { from Rattle.mid.types use Inst as MidInst };
ghost { from Rattle.mid_func.specs.Filled use Room };
ghost { from Rattle.select_base.specs.Steps use RowOk, list_ids };
ghost {
  from Rattle.select_base.specs.Views use
    AddrIn, AddrOk, AddrStood, Defined, Did, OnlyList, OperandIn, OperandStood, ReadOk,
    Ready as Ready_, RegOk, RowsKeepMemory, Stood, TablesSized
};
ghost { from RattleLemmas.Tests use Passes as T, is_one_of as has_key };
ghost { from native.List use get_or };

use crate::chip::Chip;
use crate::cx::{CxOf, Tables};
use mid::{Addr, Base, Func, Index, Inst, Operand, Reg};
use mid_func::regs;
use mid_func::regs::Regs;

/// How many instructions back a search goes.
const MAX_WINDOW: u32 = 24;

#[derive(Drop)]
pub enum Found {
    /// The instruction at row `at` is the last before the point asked about to write the register.
    Def { inst: Inst, at: u32 },
    Unseen,
}

pub fn listed(list: &Regs, r: Reg) -> bool
    requires { Room list.now }
    ensures { result ≡ has_key (list_ids list.now) r.id }
{
    for k in 0..list.len {
        if list.regs[k].id == r.id {
            return true;
        }
    }
    false
}

fn writes(f: &Func, s: &mut Tables, row: u32, r: Reg) -> bool
    requires {
        MidGrown.Sized f.now × TablesSized s.old × (row < INSTS) × Shaped f.now × RowOk f.now row
    }
    ensures {
        TablesSized s.new
        × OnlyList s.old s.new
        × (result ≡ has_key
              (line_writes (Mid.line_of f.now (get_or f.now.insts row MidInst.Nop)))
              r.id)
    }
{
    regs::writes(f, &f.insts[row as usize], &mut s.list);
    listed(&s.list, r)
}

fn reads(f: &Func, s: &mut Tables, row: u32, r: Reg) -> bool
    requires {
        MidGrown.Sized f.now × TablesSized s.old × (row < INSTS) × Shaped f.now × RowOk f.now row
    }
    ensures {
        TablesSized s.new
        × OnlyList s.old s.new
        × (result ≡ has_key
              (line_reads (Mid.line_of f.now (get_or f.now.insts row MidInst.Nop)))
              r.id)
    }
{
    regs::reads(f, &f.insts[row as usize], &mut s.list);
    listed(&s.list, r)
}

/// The definition of `r` that reaches row `point`, if it is within the window.
pub fn writer<S: Chip>(cx: &mut CxOf<S>, r: Reg, point: u32) -> Found
    requires ready_reg_point { Ready_ S-Chip.chip cx.old × RegOk cx.old r × (point ≤ cx.old.at) }
    ensures { Did S-Chip.chip cx.old cx.new [] × Defined cx.old r.id point result }
{
    let mut at = point;
    while at > cx.first && point - at < MAX_WINDOW {
        at -= 1;
        if writes(cx.f, cx.s, at, r) {
            let inst = cx.f.insts[at as usize];
            return Found::Def { inst, at };
        }
    }
    Found::Unseen
}

/// As `writer`, but `Unseen` unless folding the definition into the instruction at `point` leaves
/// it dead. That test is about cost only: `unchanged_since` decides whether a fold is right.
pub fn sole_def<S: Chip>(cx: &mut CxOf<S>, r: Reg, point: u32) -> Found
    requires ready_reg_point { Ready_ S-Chip.chip cx.old × RegOk cx.old r × (point ≤ cx.old.at) }
    ensures { Did S-Chip.chip cx.old cx.new [] × Defined cx.old r.id point result }
{
    sole_def_for(cx, r, point, point)
}

/// The same, where the instruction at `reader` reads `r` and is itself absorbed at `point`.
pub fn sole_def_for<S: Chip>(cx: &mut CxOf<S>, r: Reg, point: u32, reader: u32) -> Found
    requires ready_reg_point { Ready_ S-Chip.chip cx.old × RegOk cx.old r × (point ≤ cx.old.at) }
    ensures { Did S-Chip.chip cx.old cx.new [] × Defined cx.old r.id point result }
{
    sole_def_among(cx, r, point, reader, reader)
}

/// The same, where the rows from `first` to `last` are absorbed.
pub fn sole_def_among<S: Chip>(cx: &mut CxOf<S>, r: Reg, point: u32, first: u32, last: u32) -> Found
    requires ready_reg_point { Ready_ S-Chip.chip cx.old × RegOk cx.old r × (point ≤ cx.old.at) }
    ensures { Did S-Chip.chip cx.old cx.new [] × Defined cx.old r.id point result }
{
    let found = writer(cx, r, point);
    let mut row = match found {
        Found::Def { at, .. } => at + 1,
        Found::Unseen => return found,
    };
    while row < cx.at {
        let counts = (row < first) | (row > last);
        if counts && reads(cx.f, cx.s, row, r) {
            return Found::Unseen;
        }
        if row >= point && writes(cx.f, cx.s, row, r) {
            return found;
        }
        row += 1;
    }
    if cx.s.dies(cx.block, r) {
        found
    } else {
        Found::Unseen
    }
}

/// Whether `r` holds at the current instruction what it held before row `from`.
pub fn unchanged_since<S: Chip>(cx: &mut CxOf<S>, r: Reg, from: u32) -> bool
    requires ready_reg_from { Ready_ S-Chip.chip cx.old × RegOk cx.old r × (cx.old.first ≤ from) }
    ensures { Did S-Chip.chip cx.old cx.new [] × (T result → Stood cx.old r.id from) }
{
    for row in from..cx.at {
        if writes(cx.f, cx.s, row, r) {
            return false;
        }
    }
    true
}

pub fn operand_unchanged_since<S: Chip>(cx: &mut CxOf<S>, operand: Operand, from: u32) -> bool
    requires ready_operand_from {
        Ready_ S-Chip.chip cx.old × OperandIn cx.old operand × (cx.old.first ≤ from)
    }
    ensures { Did S-Chip.chip cx.old cx.new [] × (T result → OperandStood cx.old operand from) }
{
    match operand {
        Operand::Reg { reg } => unchanged_since(cx, reg, from),
        Operand::Imm { .. } => true,
    }
}

pub fn addr_unchanged_since<S: Chip>(cx: &mut CxOf<S>, addr: Addr, from: u32) -> bool
    requires ready_addr_from { Ready_ S-Chip.chip cx.old × AddrIn cx.old addr × (cx.old.first ≤ from) }
    ensures { Did S-Chip.chip cx.old cx.new [] × (T result → AddrStood cx.old addr from) }
{
    if let Base::Reg { reg } = addr.base {
        if !unchanged_since(cx, reg, from) {
            return false;
        }
    }
    match addr.index {
        Index::None => true,
        Index::Scaled { reg, .. } => unchanged_since(cx, reg, from),
    }
}

/// The address that a `Lea` left in `r` for this line alone, or else `r` as an address.
pub fn address_in<S: Chip>(cx: &mut CxOf<S>, r: Reg) -> Addr
    requires ready_read { Ready_ S-Chip.chip cx.old × ReadOk cx.old r }
    ensures { Did S-Chip.chip cx.old cx.new [] × AddrOk cx.new result }
{
    let point = cx.at;
    if let Found::Def {
        inst: Inst::Lea { addr, .. },
        at,
    } = sole_def(cx, r, point)
    {
        if addr_unchanged_since(cx, addr, at) {
            return addr;
        }
    }
    Addr {
        base: Base::Reg { reg: r },
        index: Index::None,
        disp: 0,
    }
}

/// Whether memory holds before row `to` what it held before row `from`.
pub fn memory_unchanged_since(f: &Func, from: u32, to: u32) -> bool
    requires { MidGrown.Sized f.now × (to ≤ INSTS) }
    ensures { T result → RowsKeepMemory f.now from to }
{
    for row in from..to {
        if regs::writes_memory(&f.insts[row as usize]) {
            return false;
        }
    }
    true
}
