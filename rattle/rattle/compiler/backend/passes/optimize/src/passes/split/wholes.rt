// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Gathers the split locals that a leaf needs whole.

ghost { from Rattle.mir.specs.Bodies use statement_of };
ghost { from Rattle.mir.specs.Meaning use operand_of, rvalue_of };
ghost { from Rattle.mir_optimizer.specs.Traversal.Bodies.Typing use OperandIn, keeps_terms };
ghost { from Rattle.mir_optimizer.specs.Locals.Keeping use gathered_by, waits };
ghost {
  from Rattle.mir_optimizer.specs.Traversal.Scoping use IsAllowed, NamesOnly, StaysScoped, below
};
ghost {
  from Rattle.mir_optimizer.specs.Locals.Splitting use
    AddsTyped, AreFirst, CanStore, Fits, Gathering, GathersOne, HasRead, IfPartsIn, IsOld, IsReady,
    IsWhole, ReadBelow, SplitAreFirst, StillReads, as_wholes, parts_in, wholes_scope
};
ghost { from Rattle.mir_optimizer.specs.Traversal.Taming use AddsNoExit };
ghost { from Rattle.mir_optimizer.specs.Traversal.Walking use Wrote };
ghost { from RattleDenotation.Context use Context };
ghost { from RattleLanguage.Proofs.Options use All };
ghost { use RattleLanguage.Syntax };
ghost { from RattleMirOptimizer.Promote.Reads use operands_of };
ghost { from native.List use get_elem? as slice_get };
ghost { from std.List use map };

use super::keeping::is_method;
use super::part::Job;
use super::plan::Plan;
use crate::mapping::Mapping;
use crate::table::Table;
use crate::writer::Writer;
use mir::{List, Local, Operand, Rvalue, Statement, TermIndex, Ty};

/// What stands for the split locals in one leaf.
#[derive(Drop)]
pub struct Wholes<'p> {
    pub plan: &'p Plan,
    /// A split local, and a temporary that has its value.
    pub reads: Table<(Local, Local)>,
}

impl<'p> Mapping for Wholes<'p> {
    ghost maps = { as_wholes };

    ghost scoping = { wholes_scope };

    ghost typing = { keeps_terms λ _ _. ⊤ };

    #[inline]
    fn operand(&mut self, operand: Operand) -> Operand {
        whole(self.plan, &self.reads, operand)
    }

    #[inline]
    fn local(&mut self, local: Local) -> Local {
        local
    }

    #[inline]
    fn ty(&mut self, ty: Ty) -> Ty {
        ty
    }

    #[inline]
    fn term(&mut self, index: TermIndex) -> TermIndex {
        index
    }
}

#[inline]
pub fn whole(plan: &Plan, reads: &Table<(Local, Local)>, operand: Operand) -> Operand
    requires { IsAllowed (IsReady plan.now reads.now) (operand_of operand) }
    ensures value { IsWhole plan.now reads.now (operand_of operand) (operand_of result) }
    ensures scoped {
        (count : ℕ)
        → length plan.now.types ≤ count
        → ReadBelow count reads.now
        → IsAllowed (below count) (operand_of result)
    }
    ensures typed {
        (count : ℕ) → OperandIn count (operand_of operand) → OperandIn count (operand_of result)
    }
{
    let Operand::Copy(local) = operand else {
        return operand;
    };
    let Some(_) = plan.part(local) else {
        return operand;
    };
    Operand::Copy(temporary_for(reads, local))
}

pub fn gather_for(
    leaf: &Statement<'_>,
    plan: &Plan,
    locals: &mut Table<Ty>,
    out: &mut Writer,
) -> Table<(Local, Local)>
    requires locals { plan.now.first_temporary ≤ length locals.old }
    requires names { NamesOnly (IsOld plan.now) (statement_of leaf.now) }
    ensures ready {
        All (IsAllowed (IsReady plan.now result)) (gathered_by (statement_of leaf.now))
    }
    ensures gathers {
        (operands : _) × Wrote out.old out.new
          (Gathering plan.now locals.old locals.new operands result)
        × ((c : Context)
            → CanStore c (parts_in plan.now.parts) (statement_of leaf.now)
            → SplitAreFirst c plan.now (statement_of leaf.now) operands)
    }
    ensures scoped {
        (count : ℕ)
        → Fits count plan.now
        → length locals.new ≤ count
        → StaysScoped out.old out.new count × ReadBelow count result
    }
    ensures tame { AddsNoExit out.old out.new }
    ensures typed { IfPartsIn plan.now (AddsTyped out.old out.new locals.old locals.new) }
{
    match leaf {
        Statement::Return(value) => gather_one(*value, plan, locals, out),
        Statement::Store(_, value) => gather_one(*value, plan, locals, out),
        Statement::Call(_, callee, arguments) => {
            if is_method(callee) {
                return gather_all(List::empty(), plan, locals, out);
            }
            gather_all(arguments.clone(), plan, locals, out)
        }
        Statement::Assign(_, rvalue) => gather_operands(rvalue, plan, locals, out),
        _ => gather_all(List::empty(), plan, locals, out),
    }
}

fn gather_operands(
    rvalue: &Rvalue<'_>,
    plan: &Plan,
    locals: &mut Table<Ty>,
    out: &mut Writer,
) -> Table<(Local, Local)>
    requires locals { plan.now.first_temporary ≤ length locals.old }
    requires names { All (IsAllowed (IsOld plan.now)) (operands_of (rvalue_of rvalue.now)) }
    ensures ready {
        All
          (IsAllowed (IsReady plan.now result))
          (cond (waits (rvalue_of rvalue.now)) (operands_of (rvalue_of rvalue.now)) [])
    }
    ensures gathers {
        (operands : _) × Wrote out.old out.new
          (Gathering plan.now locals.old locals.new operands result)
        × ((c : Context) (x : ℕ) → AreFirst c (Syntax.assign x (rvalue_of rvalue.now)) operands)
    }
    ensures scoped {
        (count : ℕ)
        → Fits count plan.now
        → length locals.new ≤ count
        → StaysScoped out.old out.new count × ReadBelow count result
    }
    ensures tame { AddsNoExit out.old out.new }
    ensures typed { IfPartsIn plan.now (AddsTyped out.old out.new locals.old locals.new) }
{
    match rvalue {
        Rvalue::Operand(value) => gather_one(*value, plan, locals, out),
        Rvalue::Construct(_, _, operands) => gather_all(operands.clone(), plan, locals, out),
        Rvalue::Intrinsic(_, operands) => gather_all(operands.clone(), plan, locals, out),
        _ => gather_all(List::empty(), plan, locals, out),
    }
}

fn gather_one(
    operand: Operand,
    plan: &Plan,
    locals: &mut Table<Ty>,
    out: &mut Writer,
) -> Table<(Local, Local)>
    requires locals { plan.now.first_temporary ≤ length locals.old }
    requires names { IsAllowed (IsOld plan.now) (operand_of operand) }
    ensures ready { IsAllowed (IsReady plan.now result) (operand_of operand) }
    ensures gathers {
        Wrote out.old out.new (Gathering plan.now locals.old locals.new [ operand ] result)
    }
    ensures scoped {
        (count : ℕ)
        → Fits count plan.now
        → length locals.new ≤ count
        → StaysScoped out.old out.new count × ReadBelow count result
    }
    ensures tame { AddsNoExit out.old out.new }
    ensures typed { IfPartsIn plan.now (AddsTyped out.old out.new locals.old locals.new) }
{
    let mut reads = Table::new();
    gather(operand, plan, &mut reads, locals, out);
    reads
}

fn gather_all(
    mut operands: List<'_, Operand>,
    plan: &Plan,
    locals: &mut Table<Ty>,
    out: &mut Writer,
) -> Table<(Local, Local)>
    requires locals { plan.now.first_temporary ≤ length locals.old }
    requires names { All (IsAllowed (IsOld plan.now)) (map operand_of operands) }
    ensures ready { All (IsAllowed (IsReady plan.now result)) (map operand_of operands) }
    ensures gathers {
        Wrote out.old out.new (Gathering plan.now locals.old locals.new operands result)
    }
    ensures scoped {
        (count : ℕ)
        → Fits count plan.now
        → length locals.new ≤ count
        → StaysScoped out.old out.new count × ReadBelow count result
    }
    ensures tame { AddsNoExit out.old out.new }
    ensures typed { IfPartsIn plan.now (AddsTyped out.old out.new locals.old locals.new) }
{
    let mut reads = Table::new();
    'operands: while let Some(operand) = operands.next() {
        gather(operand, plan, &mut reads, locals, out);
    }
    reads
}

#[inline]
fn gather(
    operand: Operand,
    plan: &Plan,
    reads: &mut Table<(Local, Local)>,
    locals: &mut Table<Ty>,
    out: &mut Writer,
)
    requires { IsAllowed (IsOld plan.now) (operand_of operand) }
    ensures ready { IsAllowed (IsReady plan.now reads.new) (operand_of operand) }
    ensures keeps { StillReads reads.old reads.new }
    ensures gathers {
        Wrote out.old out.new
          (GathersOne plan.now operand (locals.old, reads.old) (locals.new, reads.new))
    }
    ensures grows { length locals.old ≤ length locals.new }
    ensures scoped {
        (count : ℕ)
        → Fits count plan.now
        → length locals.new ≤ count
        → StaysScoped out.old out.new count
          × (ReadBelow count reads.old → ReadBelow count reads.new)
    }
    ensures tame { AddsNoExit out.old out.new }
    ensures typed { IfPartsIn plan.now (AddsTyped out.old out.new locals.old locals.new) }
{
    let Operand::Copy(local) = operand else {
        return;
    };
    let Some(part) = plan.part(local) else {
        return;
    };
    let temporary = locals.push(part.ty);
    part.by_variant(Job::BuildIn(temporary), part, out);
    reads.push((local, temporary));
}

fn temporary_for(reads: &Table<(Local, Local)>, local: Local) -> Local
    requires { HasRead reads.now local }
    ensures { (index : ℕ) × (slice_get reads.now index ≡ Some (local, result)) }
{
    for index in 0..reads.len() {
        let read = reads.item(index);
        if read.0 == local {
            return read.1;
        }
    }
    unreachable!()
}
