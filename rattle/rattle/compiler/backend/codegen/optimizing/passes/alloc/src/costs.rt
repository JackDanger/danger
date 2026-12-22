// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Spill costs and register hints. A bundle's cost estimates its memory accesses if spilled,
//! weighted by how often each block runs.

ghost { from Rattle.low_func.specs.Named use SignatureFits };
ghost { from Rattle.register_alloc.specs.Input use Calls, Shaped };
ghost { from Rattle.register_alloc.specs.Ranges use Costed, CostsGrew, Listed, Ranged, Same };
ghost { from Rattle.wide_low.specs.TheConstants use INSTS };

use crate::names::Names;
use crate::operands;
use crate::regions::Regions;
use crate::vregs::{Kind, VRegs};
use ids::{Label, Signatures};
use low_func::regs::Locs;
use low_func::target::{FuncOf, Machine};
use low_func::{regs, rows};
use wide_low::{Inst, Loc, Term};

/// For one side of a move, whose other side is `other`.
fn add_move_cost(vs: &mut VRegs, side: Loc, other: Loc, frequency: u64)
    requires { Ranged vs.old × (frequency ≤ 2 ^ 30) × Costed (2 ^ 58) vs.old }
    ensures { Ranged vs.new × Same vs.old vs.new × CostsGrew vs.old vs.new (2 ^ 31) }
{
    let Kind::Virtual { vreg } = vs.bundle_of(side) else {
        return;
    };
    if let Kind::Physical { bit } = vs.kind_of(other) {
        vs.hints[vreg.id as usize] |= 1 << bit;
    }
    if !vs.is_in(other, vreg) {
        vs.spill_costs[vreg.id as usize] += frequency;
    }
}

fn add_operand_costs(vs: &mut VRegs, os: &operands::Operands, frequency: u64)
    requires {
        Ranged vs.old × Listed vs.old.count os.now × (frequency ≤ 2 ^ 30) × Costed (2 ^ 58) vs.old
    }
    ensures { Ranged vs.new × Same vs.old vs.new × CostsGrew vs.old vs.new (4 * 2 ^ 31) }
{
    for k in 0..os.len {
        let row = &os.rows[k];
        // A spilled operand counts once where it folds or is set again, and else twice.
        let is_cheap = row.folds || vs.constant(row.bundle).is_some();
        let accesses = if is_cheap { 1 } else { 2 };
        vs.spill_costs[row.bundle.id as usize] += accesses * frequency;
    }
}

/// Whether the row is before `end` and a call in line. The move before it vanishes unless it comes from a slot, so it
/// counts as an operand that does not fold.
fn is_in_line<M: Machine>(f: &FuncOf<M>, sigs: &Signatures, row: u32, end: u32) -> bool
    requires { end ≤ INSTS }
{
    if row >= end {
        return false;
    }
    let inst = rows::inst(f, row as usize);
    matches!(*inst, Inst::Call { .. }) && !regs::clobbers(sigs, inst)
}

fn inst_costs<M: Machine>(
    names: &Names,
    vs: &mut VRegs,
    inst: &Inst<M::Op>,
    nth: u32,
    frequency: u64,
    is_operand: bool,
    os: &mut operands::Operands,
)
    requires { Ranged vs.old × (frequency ≤ 2 ^ 30) × Costed (2 ^ 57) vs.old }
    ensures { Ranged vs.new × Same vs.old vs.new × CostsGrew vs.old vs.new (2 ^ 33) }
{
    match *inst {
        Inst::Nop | Inst::Call { .. } | Inst::Havoc { .. } => {}
        Inst::Move { dst, src } => {
            add_move_cost(vs, dst, src, frequency);
            add_move_cost(vs, src, dst, frequency);
            if is_operand {
                add_move_cost(vs, src, dst, frequency);
            }
        }
        Inst::Address { dst, .. } => {
            operands::of_address(vs, dst, os);
            add_operand_costs(vs, os, frequency);
        }
        Inst::Op { op } => {
            operands::of_op(vs, names, nth, M::fold(op), os);
            add_operand_costs(vs, os, frequency);
        }
    }
}

fn term_costs<M: Machine>(
    sigs: &Signatures,
    f: &FuncOf<M>,
    vs: &mut VRegs,
    term: &Term<M::Cond>,
    frequency: u64,
    locs: &mut Locs,
    os: &mut operands::Operands,
)
    requires {
        SignatureFits sigs.now f.now.id
        × Ranged vs.old
        × (frequency ≤ 2 ^ 30)
        × Costed (2 ^ 57) vs.old
    }
    ensures { Ranged vs.new × Same vs.old vs.new × CostsGrew vs.old vs.new (2 ^ 33) }
{
    if let Term::Table {
        index,
        base,
        target,
        ..
    } = *term
    {
        operands::of_table(vs, index, base, target, os);
    } else {
        regs::term_reads::<M>(sigs, f, term, locs);
        operands::of_branch(vs, locs, os);
    }
    add_operand_costs(vs, os, frequency);
}

pub fn fill<M: Machine>(
    f: &FuncOf<M>,
    sigs: &Signatures,
    names: &Names,
    regions: &Regions,
    vs: &mut VRegs,
)
    requires { Shaped f.now × Calls sigs.now f.now × Ranged vs.old }
    ensures { Ranged vs.new × Same vs.old vs.new }
{
    for id in 0..vs.count {
        vs.spill_costs[id as usize] = 0;
    }
    let mut locs = Locs::new();
    let mut os = operands::Operands::new();
    for b in 0..f.nblocks {
        let block = rows::block(f, b);
        let insts = block.insts;
        let frequency = regions.frequency(Label { id: b as u32 });
        for k in insts.first..insts.first + insts.len {
            let is_operand = is_in_line::<M>(f, sigs, k + 1, insts.first + insts.len);
            inst_costs::<M>(
                names,
                vs,
                rows::inst(f, k as usize),
                k,
                frequency,
                is_operand,
                &mut os,
            );
        }
        term_costs::<M>(sigs, f, vs, &block.term, frequency, &mut locs, &mut os);
    }
}
