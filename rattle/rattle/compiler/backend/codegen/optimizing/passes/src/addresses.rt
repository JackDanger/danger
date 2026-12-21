// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Computes an address again at each call that passes it: one in the stack area, or past a parameter.
//!
//! `simplify` computes each address once. Keeping that across calls takes a callee-saved register or
//! a spill, and either costs more than a `lea`. Selection drops the original if nothing else reads it.

ghost { from Rattle.ids.specs.Rows use rows as rows_at };
ghost { from Rattle.mid.specs.Graph use graph, line_of };
ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid.specs.Shape use Below, Within, operand_regs, operands_regs };
ghost { from Rattle.mid.specs.TheConstants use BLOCKS, INSTS, REGS };
ghost { from Rattle.mid.types use Reg-Type as Reg };
ghost { from Rattle.o3_passes.specs.Internal.Addresses use Recomputed };
ghost {
  from Rattle.o3_passes.specs.Internal.Rebuilding use
    Closes, HasRest, HasRoom, HasStarted, IsWrittenTo, Opens, PassesAll, PassesOne, Rewrites,
    rows_in
};
ghost {
  from Rattle.o3_passes.specs.Internal.Surveying use
    AreNoted, BaseIsBelow, Computes, Covers, Describes, HasBases, IsDestination, IsLater, IsRowOf,
    IsSurveyed, Notes, is_steady, lines_in
};
ghost { from Rattle.o3_passes.types use addresses-Written as Written };
ghost { from Rattle.simplify.specs.Kept use Good };
ghost { from Rattle.simplify_theory.specs.Uses use All, OfReg, base as base_operand };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from std.List use map };

use crate::load::copy;
use crate::tables::first;
use ids::{Class, Run};
use mid::{Addr, BLOCKS, Base, Block, Func, INSTS, Index, Inst, LISTS, Operand, REGS, Reg};
use mid_pairs::insts::{Output, output_of};

/// What a function writes to one register.
#[derive(Clone, Copy)]
enum Written {
    Nothing,
    /// Only what the caller passes.
    Parameter,
    /// Only the address at this offset from the base.
    Address(Base, i32),
    Other,
}

/// The tables that change.
#[derive(Drop)]
struct Rebuilt {
    blocks: Vec<Block>,
    instructions: Vec<Inst>,
    operands: Vec<Operand>,
    classes: Vec<Class>,
}

/// Returns whether it wrote `out`.
pub fn recompute(function: &Func, out: &mut Func) -> bool
    ensures recomputed { IsTrue result → Recomputed (graph function.now) (graph out.new) }
    ensures counted { IsTrue result → out.new.ninsts ≤ INSTS }
    ensures untouched { ¬ (IsTrue result) → out.new ≡ out.old }
{
    if !mid_func::shape::fits(function) {
        return false;
    }
    let written = survey(function);
    if !has_address(&written) {
        return false;
    }

    let mut rebuilt = Rebuilt::new(function);
    for index in 0..function.nblocks {
        rebuilt.block(function, &written, index);
        if !rebuilt.fits() {
            return false;
        }
    }

    rebuilt.write(out);
    copy_the_rest(function, out);
    true
}

fn rows<T>(table: &[T], run: Run) -> &[T]
    requires { Within run (length table.now) }
    ensures { result.now ≡ rows_at table.now run }
{
    let start = run.first as usize;
    &table[start..start + run.len as usize]
}

fn between(start: usize, end: usize) -> Run
    requires { (start ≤ end) × end < 2 ^ 32 }
    ensures { (result.first ≡ start) × (start + result.len ≡ end) }
{
    Run {
        first: start as u32,
        len: (end - start) as u32,
    }
}

fn survey(function: &Func) -> Vec<Written>
    requires { Good function.now }
    ensures surveyed { IsSurveyed function.now result }
    ensures has_each { length result ≡ function.now.nregs }
{
    let mut written = vec![Written::Nothing; function.nregs];
    note_function(&mut written, function);
    written
}

fn note_function(written: &mut [Written], function: &Func)
    requires {
        Good function.now × (length written.old ≡ function.now.nregs) × HasBases written.old
    }
    ensures { IsSurveyed function.now written.new }
{
    let parameters = rows(&function.results, function.params);
    note_all(written, parameters, Written::Parameter);
    for block in first(&function.blocks, function.nblocks) {
        note_block(written, function, block);
    }
}

fn note_block(written: &mut [Written], function: &Func, block: &Block)
    requires {
        Good function.now
        × Within block.now.insts function.now.ninsts
        × (length written.old ≡ function.now.nregs)
        × HasBases written.old
    }
    ensures bases { HasBases written.new }
    ensures later { IsLater written.old written.new }
    ensures covers { All (Covers written.new) (lines_in function.now block.now) }
{
    for instruction in rows(&function.insts, block.insts) {
        note_instruction(written, function, instruction);
    }
}

fn note_instruction(written: &mut [Written], function: &Func, instruction: &Inst)
    requires {
        Sized function.now
        × IsRowOf function.now instruction.now
        × (length written.old ≡ function.now.nregs)
        × HasBases written.old
    }
    ensures bases { HasBases written.new }
    ensures later { IsLater written.old written.new }
    ensures covers { Covers written.new (line_of function.now instruction.now) }
{
    if let Inst::Call { results, .. } = *instruction {
        note_all(written, rows(&function.results, results), Written::Other);
    } else if let Some(register) = destination(instruction) {
        note(written, register, what_it_writes(instruction));
    }
}

fn note_all(written: &mut [Written], registers: &[Reg], value: Written)
    requires below { Below (length written.old) (map (λ (it : Reg). it.id) registers.now) }
    requires something { ¬ (value ≡ Written.Nothing) }
    requires bases { HasBases written.old × BaseIsBelow (length written.old) value }
    ensures bases { HasBases written.new }
    ensures later { IsLater written.old written.new }
    ensures covers { AreNoted written.new value registers.now }
{
    for &register in registers {
        note(written, register, value);
    }
}

fn note(written: &mut [Written], register: Reg, value: Written)
    requires listed { register.id < length written.old }
    requires bases { HasBases written.old × BaseIsBelow (length written.old) value }
    ensures bases { HasBases written.new }
    ensures later { IsLater written.old written.new }
    ensures notes { Notes written.new register.id value }
{
    let is_first = matches!(written[register.id as usize], Written::Nothing);
    written[register.id as usize] = if is_first { value } else { Written::Other };
}

fn what_it_writes(instruction: &Inst) -> Written
    ensures { Describes instruction.now result }
{
    match *instruction {
        Inst::Lea {
            addr: Addr {
                base,
                index: Index::None,
                disp,
            },
            ..
        } => Written::Address(base, disp),
        _ => Written::Other,
    }
}

fn destination(instruction: &Inst) -> Option<Reg>
    ensures { IsDestination instruction.now result }
{
    match output_of(instruction) {
        Output::Written { reg } => Some(reg),
        Output::Nothing => None,
    }
}

fn has_address(written: &[Written]) -> bool
    requires { HasBases written.now × (length written.now ≤ REGS) }
{
    for register in 0..written.len() {
        if compute(written, register as u32, register as u32).is_some() {
            return true;
        }
    }
    false
}

fn is_steady(written: &[Written], base: Base) -> bool
    requires { OfReg (λ register. register < length written.now) (base_operand base) }
    ensures { result ≡ is_steady written.now base }
{
    match base {
        Base::Reg { reg } => matches!(written[reg.id as usize], Written::Parameter),
        Base::Area => true,
    }
}

/// The line that puts in `register` the address that `from` always holds, if it holds one.
fn compute(written: &[Written], from: u32, register: u32) -> Option<Inst>
    requires { (from < length written.now) × HasBases written.now }
    ensures { Computes written.now from register result }
{
    let Written::Address(base, disp) = written[from as usize] else {
        return None;
    };
    if !is_steady(written, base) {
        return None;
    }
    Some(Inst::Lea {
        dst: Reg { id: register },
        addr: Addr {
            base,
            index: Index::None,
            disp,
        },
    })
}

impl Rebuilt {
    fn new(function: &Func) -> Rebuilt
        requires { Sized function.now }
        ensures { HasStarted function.now result }
    {
        Rebuilt {
            blocks: Vec::with_capacity(function.nblocks),
            instructions: Vec::with_capacity(function.ninsts),
            operands: first(&function.operands, function.noperands).to_vec(),
            classes: first(&function.classes, function.nregs).to_vec(),
        }
    }

    fn block(&mut self, function: &Func, written: &[Written], index: usize)
        requires {
            Good function.now
            × (index < function.now.nblocks)
            × (function.now.nregs ≤ length self.old.classes)
            × (length written.now ≡ function.now.nregs)
            × HasRoom self.old
            × HasBases written.now
        }
        ensures { Closes function.now written.now index self.old self.new }
    {
        let block = function.blocks[index];
        let start = self.instructions.len();
        if index == 0 {
            self.set_addresses(written, function.nregs);
        }
        for instruction in rows(&function.insts, block.insts) {
            self.instruction(function, written, instruction);
        }
        self.blocks.push(Block {
            insts: between(start, self.instructions.len()),
            term: block.term,
        });
    }

    /// A call may come before the line that sets what it passes. With these lines every reader sees
    /// the same address then, and otherwise they are dead.
    fn set_addresses(&mut self, written: &[Written], registers: usize)
        requires { (registers ≤ length written.now) × (registers ≤ REGS) × HasBases written.now }
        ensures opens { Opens written.now registers self.old self.new }
        ensures grows { rows_in self.new ≤ rows_in self.old + registers }
    {
        for register in 0..registers {
            if let Some(line) = compute(written, register as u32, register as u32) {
                self.instructions.push(line);
            }
        }
    }

    fn instruction(&mut self, function: &Func, written: &[Written], instruction: &Inst)
        requires {
            Sized function.now
            × IsRowOf function.now instruction.now
            × (function.now.nregs ≤ length self.old.classes)
            × (length written.now ≡ function.now.nregs)
            × (rows_in self.old < 2 ^ 31 + 2 ^ 24)
            × HasBases written.now
        }
        ensures rewrites { Rewrites function.now written.now instruction.now self.old self.new }
        ensures grows { rows_in self.new ≤ rows_in self.old + 1024 }
    {
        let Inst::Call {
            callee,
            args,
            results,
        } = *instruction
        else {
            return self.instructions.push(*instruction);
        };

        // Copies of a call share their arguments, so this writes new ones.
        let args = self.arguments(written, rows(&function.operands, args));
        self.instructions.push(Inst::Call {
            callee,
            args,
            results,
        });
    }

    fn arguments(&mut self, written: &[Written], arguments: &[Operand]) -> Run
        requires {
            Below (length written.now) (operands_regs arguments.now)
            × (rows_in self.old + 3 * length arguments.now < 2 ^ 32)
            × HasBases written.now
        }
        ensures passes { PassesAll written.now arguments.now result self.old self.new }
        ensures grows { rows_in self.new ≤ rows_in self.old + 3 * length arguments.now }
    {
        let start = self.operands.len();
        for &argument in arguments {
            let passed = self.argument(written, argument);
            self.operands.push(passed);
        }
        between(start, self.operands.len())
    }

    fn argument(&mut self, written: &[Written], argument: Operand) -> Operand
        requires {
            Below (length written.now) (operand_regs argument)
            × (rows_in self.old < 2 ^ 32)
            × HasBases written.now
        }
        ensures passes { PassesOne written.now argument result self.old self.new }
        ensures grows { rows_in self.new ≤ rows_in self.old + 2 }
    {
        let Operand::Reg { reg } = argument else {
            return argument;
        };
        let id = self.classes.len() as u32;
        let Some(line) = compute(written, reg.id, id) else {
            return argument;
        };

        self.classes.push(Class::Int);
        self.instructions.push(line);
        Operand::Reg { reg: Reg { id } }
    }

    fn fits(&self) -> bool
        ensures { IsTrue result → HasRoom self.now }
    {
        (self.instructions.len() <= INSTS)
            & (self.operands.len() <= LISTS)
            & (self.classes.len() <= REGS)
    }

    fn write(&self, out: &mut Func)
        requires { HasRoom self.now × length self.now.blocks ≤ BLOCKS }
        ensures { IsWrittenTo self.now out.new }
    {
        out.nblocks = copy(&mut out.blocks, &self.blocks);
        out.ninsts = copy(&mut out.insts, &self.instructions);
        out.noperands = copy(&mut out.operands, &self.operands);
        out.nregs = copy(&mut out.classes, &self.classes);
    }
}

fn copy_the_rest(function: &Func, out: &mut Func)
    requires { Sized function.now }
    ensures { HasRest function.now out.old out.new }
{
    out.nresults = copy(
        &mut out.results,
        first(&function.results, function.nresults),
    );
    out.ncases = copy(&mut out.cases, first(&function.cases, function.ncases));
    out.params = function.params;
    out.area = function.area;
    out.full = function.full;
}
