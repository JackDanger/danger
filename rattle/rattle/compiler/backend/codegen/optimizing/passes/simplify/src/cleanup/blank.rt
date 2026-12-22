// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Drops a store of a word that may hold anything: the word takes the bytes that memory has there.

ghost { from Rattle.mid.types use Operand };
ghost { from Rattle.mid_flow.specs.Same use SameEdges };
ghost { from Rattle.simplify.specs.Filling use Between, Fills, Owns };
ghost { from Rattle.simplify.specs.Kept use Good, Kept as Kept_ };
ghost { from Rattle.simplify.specs.Bounds.Marks use row_at };
ghost { from Rattle.simplify.specs.Merging use Alone, RowOf };
ghost { from Rattle.simplify.specs.Variants use a_inst_store };
ghost { from Rattle.simplify_theory.specs.Uses use output };
ghost { from Rattle.walk_theory.specs.Filled use Spares };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use Passes as T };
ghost { from std.Option use some };

use crate::cleanup::overwritten::leaves;
use crate::edit;
use crate::edit::Written;
use crate::walk::memory::carrying::are_apart;
use ids::Class;
use machine::Width;
use mid::{Addr, Func, INSTS, Inst, Operand, Reg};

/// How many rows after a havoc are looked at. It bounds the work for each havoc.
const MAX_AHEAD: usize = 64;

#[derive(Drop)]
pub struct Tables {
    /// The rows whose stores are to stay for now.
    pub waits: [bool; INSTS],
    /// The last block that has each row.
    pub owners: [u32; INSTS],
}

#[derive(Clone, Copy)]
struct Place {
    w: Width,
    addr: Addr,
}

/// Where the instruction stores the register.
fn place_of(inst: Inst, blank: Reg) -> Option<Place>
    ensures { IfSome result λ it. inst ≡ a_inst_store it.w it.addr (Operand.Reg blank) }
{
    match inst {
        Inst::Store {
            w,
            addr,
            src: Operand::Reg { reg },
        } if reg.id == blank.id => Some(Place { w, addr }),
        _ => None,
    }
}

/// The first row after `row` that stores the register.
fn store_of(f: &Func, blank: Reg, row: usize, end: usize) -> Option<usize>
    requires { Good f.now × (row < end) × (end ≤ f.now.ninsts) }
    ensures { IfSome result λ next. (row < next) × (next < end) }
{
    for next in row + 1..end.min(row + MAX_AHEAD) {
        if place_of(f.insts[next], blank).is_some() {
            return Some(next);
        }
    }
    None
}

fn keeps(inst: Inst, blank: Reg) -> bool
    ensures { T result → ¬ (output inst ≡ some blank.id) }
{
    match edit::written_by(&inst) {
        Written::One { dst } => dst.id != blank.id,
        Written::None => true,
        Written::Many { .. } => false,
    }
}

fn spares(inst: Inst, at: Place) -> bool
    ensures { T result → Spares at.w at.addr inst }
{
    match inst {
        Inst::Load { .. } => true,
        Inst::Store { w, addr, .. } => are_apart(at.w, at.addr, w, addr),
        Inst::Copy { .. } | Inst::Bulk { .. } | Inst::Call { .. } => false,
        _ => true,
    }
}

fn holds(f: &Func, row: usize, store: usize, blank: Reg, at: Place) -> bool
    requires { Good f.now × (row < store) × (store < f.now.ninsts) }
    ensures { T result → Between f.now row store at.w at.addr blank }
{
    for next in row + 1..store {
        let inst = f.insts[next];
        if !(spares(inst, at) & leaves(inst, at.addr) & keeps(inst, blank)) {
            return false;
        }
    }
    true
}

/// A load stays if another line reads the word, so it has to suit the register.
fn fill_at(f: &mut Func, waits: &[bool; INSTS], b: usize, row: usize, inst: Inst)
    requires {
        Good f.old
        × (b < f.old.nblocks)
        × RowOf f.old b row
        × (inst ≡ row_at f.old row)
        × Alone f.old b
    }
    ensures { Fills f.old f.new }
{
    let Inst::Havoc { dst } = inst else {
        return;
    };
    let insts = f.blocks[b].insts;
    let Some(store) = store_of(f, dst, row, insts.first as usize + insts.len as usize) else {
        return;
    };
    let Some(at) = place_of(f.insts[store], dst) else {
        return;
    };
    if waits[store] || f.classes[dst.id as usize] != Class::Int {
        return;
    }
    if leaves(inst, at.addr) & holds(f, row, store, dst, at) {
        let Place { w, addr } = at;
        f.insts[row] = Inst::Load { w, dst, addr };
        f.insts[store] = Inst::Nop;
    }
}

fn fill_block(f: &mut Func, waits: &[bool; INSTS], b: usize)
    requires { Good f.old × (b < f.old.nblocks) × Alone f.old b }
    ensures { Fills f.old f.new }
{
    let insts = f.blocks[b].insts;
    for row in insts.first as usize..insts.first as usize + insts.len as usize {
        let inst = f.insts[row];
        fill_at(f, waits, b, row, inst);
    }
}

/// Whether the block stores a word soon after its havoc.
fn stores_blank(f: &Func, b: usize) -> bool
    requires { Good f.now × (b < f.now.nblocks) }
{
    let insts = f.blocks[b].insts;
    let end = insts.first as usize + insts.len as usize;
    for row in insts.first as usize..end {
        if let Inst::Havoc { dst } = f.insts[row] {
            if store_of(f, dst, row, end).is_some() {
                return true;
            }
        }
    }
    false
}

pub fn has_any(f: &Func) -> bool
    requires { Good f.now }
{
    for b in 0..f.nblocks {
        if stores_blank(f, b) {
            return true;
        }
    }
    false
}

fn claim_rows(f: &Func, t: &mut Tables)
    requires { Good f.now }
{
    for b in 0..f.nblocks {
        let insts = f.blocks[b].insts;
        for row in insts.first as usize..insts.first as usize + insts.len as usize {
            t.owners[row] = b as u32;
        }
    }
}

fn owns_rows(f: &Func, t: &Tables, b: usize) -> bool
    requires { Good f.now × (b < f.now.nblocks) }
    ensures { T result → Owns f.now t.now.owners b }
{
    let insts = f.blocks[b].insts;
    for row in insts.first as usize..insts.first as usize + insts.len as usize {
        if t.owners[row] as usize != b {
            return false;
        }
    }
    true
}

/// Whether no two blocks share a row: rows change in place.
pub fn are_alone(f: &Func, t: &mut Tables) -> bool
    requires { Good f.now }
    ensures { T result → (b : ℕ) → b < f.now.nblocks → Alone f.now b }
{
    claim_rows(f, t);
    for b in 0..f.nblocks {
        if !owns_rows(f, t, b) {
            return false;
        }
    }
    true
}

pub fn wait_for_none(f: &Func, t: &mut Tables)
    requires { Good f.now }
{
    for row in 0..f.ninsts {
        t.waits[row] = false;
    }
}

pub fn fill(f: &mut Func, t: &mut Tables)
    requires { Good f.old }
    ensures { Kept_ f.old f.new × SameEdges f.old f.new }
{
    if !are_alone(f, t) {
        return;
    }
    for b in 0..f.nblocks {
        fill_block(f, &t.waits, b);
    }
}
