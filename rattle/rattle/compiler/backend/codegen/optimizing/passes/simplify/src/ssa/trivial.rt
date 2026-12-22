// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Drops trivial phis: each input is one value or the phi's own result, as where a loop only hands
//! a value round. The function is in SSA form, and `check_rename` decides.

ghost { from Rattle.equation_func.specs.Views use StateOk, entry_rows };
ghost { from Rattle.mid.specs.Grown use RowsGrew, Sized };
ghost { from Rattle.mid.types use Func };
ghost { from Rattle.mid_flow.specs.Entries use EntriesFound };
ghost { from Rattle.mid_flow.specs.Sets use LiveSized };
ghost { from Rattle.mid_flow.specs.Tree use InOrder };
ghost { from Rattle.mid_flow.types use graph-Graph as Graph };
ghost { from Rattle.mid_func.specs.Fits use InstFits };
ghost { from Rattle.simplify.specs.Kept use Good };
ghost { from Rattle.simplify.specs.Bounds.Ssa use QueuesStay };
ghost { from Rattle.simplify.specs.View use Analyzed };

use crate::analyses::Analyses;
use crate::edit;
use crate::ssa::Tables;
use crate::ssa::rename::propose_names;
use crate::ssa::roles::{Role, Roles};
use crate::steps::keep::Renamed;
use equation_func::Tables as Equations;
use ids::{Class, Label};
use mid::{Func, Inst, Operand, REGS, Reg};
use mid_flow::live::Live;
use mid_func::build;

/// While inputs are noted, a phi register is named by itself until it has one, then by that value,
/// and by its result once it has two.
fn note_input(t: &mut Tables, roles: &Roles, inst: Inst)
    ensures { QueuesStay t.old t.new }
{
    let Inst::Move { dst, src } = inst else {
        return;
    };
    let Role::Phi { result, .. } = roles.of[dst.id as usize % REGS] else {
        return;
    };
    let name = &mut t.names[dst.id as usize % REGS];
    *name = match src {
        Operand::Reg { reg } if reg.id == result.id || reg.id == name.id => *name,
        Operand::Reg { reg } if name.id == dst.id => reg,
        _ => result,
    };
}

fn note_inputs(t: &mut Tables, f: &Func, roles: &Roles)
    requires { Good f.now }
    ensures { QueuesStay t.old t.new }
{
    for r in 0..f.nregs {
        t.names[r] = Reg { id: r as u32 };
    }
    for b in 0..f.nblocks {
        let insts = f.blocks[b].insts;
        for row in insts.first..insts.first + insts.len {
            note_input(t, roles, f.insts[row as usize]);
        }
    }
}

fn is_int(f: &Func, r: Reg) -> bool {
    match f.classes[r.id as usize % REGS] {
        Class::Int => true,
        Class::Float | Class::Low | Class::High => false,
    }
}

/// If the row reads a phi register, names its two registers for good, and returns whether the phi
/// has one value.
fn name_row(t: &mut Tables, f: &Func, roles: &Roles, inst: Inst) -> bool
    ensures { QueuesStay t.old t.new }
{
    let Inst::Move {
        dst,
        src: Operand::Reg { reg: phi },
    } = inst
    else {
        return false;
    };
    let Role::Phi { .. } = roles.of[phi.id as usize % REGS] else {
        return false;
    };
    let value = t.names[phi.id as usize % REGS];
    if value.id == phi.id || value.id == dst.id || is_int(f, value) != is_int(f, dst) {
        t.names[phi.id as usize % REGS] = phi;
        return false;
    }
    let name = t.names[value.id as usize % REGS];
    t.names[dst.id as usize % REGS] = name;
    t.names[phi.id as usize % REGS] = name;
    true
}

/// Returns whether some phi has one value. A value is named before the blocks that read it.
fn search(t: &mut Tables, f: &Func, a: &Analyses, roles: &Roles) -> bool
    requires { Good f.now × Analyzed a.now f.now }
    ensures { QueuesStay t.old t.new }
{
    note_inputs(t, f, roles);
    let mut any = false;
    for i in 0..a.graph.norder {
        let insts = f.blocks[a.graph.order[i].id as usize].insts;
        for row in insts.first..insts.first + insts.len {
            any |= name_row(t, f, roles, f.insts[row as usize]);
        }
    }
    any
}

/// Writes the row, unless it is a move to a register that another now stands for.
fn write_row(t: &Tables, f: &Func, out: &mut Func, inst: Inst)
    requires { Sized f.now × InstFits f.now inst × Sized out.old }
    ensures { Sized out.new × RowsGrew out.old out.new }
{
    if let Inst::Move { dst, .. } = inst {
        if t.names[dst.id as usize % REGS].id != dst.id {
            return;
        }
    }
    let mut renamed = edit::with_reads_renamed(f, out, &t.names, inst);
    if let Inst::Call { results, .. } = &mut renamed {
        *results = edit::copy_results(f, out, *results);
    }
    build::push(out, renamed);
}

fn write_block(t: &Tables, f: &Func, out: &mut Func, a: &Analyses, eq: &mut Equations, b: Label)
    requires {
        Good f.now
        × Sized out.old
        × Analyzed a.now f.now
        × EntriesFound a.now.live a.now.graph f.now
        × InOrder a.now.graph b.id
        × StateOk eq.old.state
        × (eq.old.entries.len ≤ entry_rows)
    }
    ensures { Sized out.new × StateOk eq.new.state × (eq.new.entries.len ≤ entry_rows) }
{
    build::start(out, b);
    propose_names(a, t, eq, b);
    let block = &f.blocks[b.id as usize];
    for row in block.insts.first..block.insts.first + block.insts.len {
        write_row(t, f, out, f.insts[row as usize]);
    }
    let term = edit::renamed_term(f, out, &t.names, block.term);
    build::end(out, b, term);
}

/// A register that keeps its name does so in every block, so the check is told once.
fn propose_kept(t: &Tables, live: &mut Live, eq: &mut Equations)
    requires { (g : Graph) × (f : Func) × EntriesFound live.old g f }
    ensures {
        ((g : Graph) (f : Func) → EntriesFound live.old g f → EntriesFound live.new g f)
        × (eq.new.entries ≡ eq.old.entries)
        × (eq.new.state ≡ eq.old.state)
    }
{
    for number in 0..live.count {
        let old = live.numbered[number];
        if t.names[old.id as usize % REGS].id == old.id
            && check_rename::propose_steady(eq, old, old)
        {
            live.leave_out(number / 64, 1 << (number % 64));
        }
    }
}

/// Writes `f` to `out` without the phis of one value, and proposes the equations between the two.
pub fn drop_phis(
    f: &Func,
    out: &mut Func,
    a: &mut Analyses,
    roles: &Roles,
    t: &mut Tables,
    eq: &mut Equations,
) -> Renamed
    requires {
        Good f.now
        × Sized out.old
        × Analyzed a.old f.now
        × LiveSized a.old.live
        × StateOk eq.old.state
    }
    ensures {
        Sized out.new
        × StateOk eq.new.state
        × Analyzed a.new f.now
        × LiveSized a.new.live
        × QueuesStay t.old t.new
    }
{
    if !search(t, f, a, roles) {
        return Renamed::Nothing;
    }
    a.live.note_uses(&a.graph, f);
    check_rename::begin(eq, f.nblocks);
    propose_kept(t, &mut a.live, eq);
    a.live.settle_entries(&a.graph, f);
    if a.live.entries.full {
        return Renamed::NoRoom;
    }
    edit::begin(f, out);
    edit::name_blocks(f, out);
    t.steady.clear(&a.live);
    for i in 0..a.graph.norder {
        write_block(t, f, out, a, eq, a.graph.order[i]);
    }
    Renamed::All
}
