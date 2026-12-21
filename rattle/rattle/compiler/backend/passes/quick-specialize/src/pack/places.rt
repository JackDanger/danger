// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Writes loads, stores and addresses, with the places that they name.

ghost { from Rattle.mir.specs.Meaning use project };
ghost {
  from Rattle.specializer.specs.Internal.Homes use
    AreHoused, IsAtHand, IsHoused, IsHousedStep, usage_at
};
ghost {
  from Rattle.specializer.specs.Internal.Packing use
    CanWriteRow, GoesOnTerms, HasPlace, IsAccessIn, IsSetOnTerms, IsStepFor, Stays, TellsFolded,
    WritesPlace, WritesRow
};
ghost { from Rattle.specializer.specs.Internal.Tables use op_of };
ghost { from Rattle.specializer.types use code-Op as Op };
ghost { from Rattle.specializer_passes.specs.Packing use is_access };
ghost { use RattleSpecializer.Code as Theory };
ghost { from RattleSpecializer.Meaning use aligned_as };

use crate::code::{ALIGNED, CONSTANT, Code, Instruction, Op, Store, Value};
use crate::pack::Packer;
use crate::pack::homes::{Homes, instruction_at};
use crate::pack::operands::{local_for, operand_of};
use crate::terms::{POINTER, Terms, output};
use mir::{List, Operand, Place, Projection, Rvalue, Statement, Ty};
use stack::Stack;

#[never_panics]
pub(super) fn write_access<level l>(
    store: &Store<'_>,
    terms: &mut Terms<'_>,
    p: &mut Packer,
    it: Instruction,
    own: u32,
)
where
    l >= 1,
    logic l
    requires set { CanWriteRow store.now terms.old p.old it own }
    requires kind { is_access (op_of it.op) ≡ true }
    requires plain { (usage_at p.old.homes.values own).is_folded ≡ false }
    requires housed { AreHoused store.now p.old.packing p.old.homes.values own }
    ensures housed { AreHoused store.now p.new.packing p.new.homes.values (own + 1) }
    ensures stays { Stays p.old p.new }
    ensures writes {
        (graph : _)
        → WritesRow store.now terms.old terms.new graph graph p.old p.new it own λ _ _. Unit
    }
{
    p.writer.projections.clear();
    let (pointer, ty) = write_place(
        store,
        terms,
        &p.homes,
        &p.packing,
        &mut p.writer.projections,
        it,
    );
    let (mut target, mut stored) = (0, pointer);
    match it.op {
        Op::Store => stored = operand_of(store, &p.homes, it.b),
        _ => {
            target = local_for(
                terms,
                &mut p.homes,
                &mut p.locals,
                own,
                if it.is_address() { POINTER } else { it.ty },
            )
        }
    }

    add_alignment(&mut p.writer.projections, it);
    let place = Place {
        pointer,
        ty,
        projections: List::new(&p.writer.projections),
    };
    match it.op {
        Op::Store => p.writer.body.push(&Statement::Store(place, stored)),
        Op::Load => p
            .writer
            .body
            .push(&Statement::Assign(target, Rvalue::Load(place))),
        Op::VariantAt => p
            .writer
            .body
            .push(&Statement::Assign(target, Rvalue::VariantAt(place))),
        _ => p
            .writer
            .body
            .push(&Statement::Assign(target, Rvalue::AddressOf(place))),
    }
}

#[never_panics]
fn add_alignment(steps: &mut Vec<Projection>, it: Instruction)
    ensures store {
        it.op ≡ Op.Store
        → (base : _)
        → project base steps.new ≡ aligned_as (eqb it.ty 0) (project base steps.old)
    }
    ensures other { ¬ (it.op ≡ Op.Store) → steps.new ≡ steps.old }
{
    if matches!(it.op, Op::Store) && it.ty != ALIGNED {
        steps.push(Projection::Unaligned);
    }
}

/// Adds the steps up to and including this one, and gives the place's pointer and type.
#[never_panics]
fn write_place<level l>(
    store: &Store<'_>,
    terms: &mut Terms<'_>,
    homes: &Homes,
    code: &Code,
    steps: &mut Vec<Projection>,
    it: Instruction,
) -> (Operand, Ty)
where
    l >= 1,
    logic l
    requires row { IsAccessIn store.now code.now it }
    requires set {
        IsSetOnTerms store.now code.now terms.old homes.now.values λ frame. HasPlace frame it
    }
    requires housed { IsHousedStep store.now code.now homes.now.values it }
    ensures {
        GoesOnTerms store.now code.now homes.now.values terms.old terms.new
          (λ frame. HasPlace frame it)
          (WritesPlace steps.old steps.new it result)
    }
{
    let (mut row, mut later) = (it, Stack::new());
    'down: while is_folded(homes, row.a) {
        later.push(row);
        row = instruction_at(store, code, row.a);
    }

    let root = (
        operand_of(store, homes, row.a),
        output::write_type(terms, row.c),
    );
    'up: loop {
        if let Some(step) = step_of(store, homes, row) {
            // `Layouts` finds a field only if the function mentions its type.
            if let Ty::Term(_) = root.1 {
                output::write_type(terms, row.ty);
            }
            steps.push(step);
        }
        let Some(next) = later.pop() else {
            return root;
        };
        row = next;
    }
}

#[inline(always)]
#[never_panics]
fn is_folded(homes: &Homes, value: Value) -> bool
    requires { value < 2 ^ 31 → value < length homes.now.values }
    ensures { TellsFolded homes.now.values value result }
{
    value < CONSTANT && homes.usage(value).is_folded
}

#[inline(always)]
#[never_panics]
fn step_of(store: &Store<'_>, homes: &Homes, it: Instruction) -> Option<Projection>
    requires at_hand {
        Theory.reads_b (op_of it.op) ≡ true → IsAtHand store.now (length homes.now.values) it.b
    }
    requires housed { Theory.reads_b (op_of it.op) ≡ true → IsHoused homes.now.values it.b }
    ensures { IsStepFor store.now homes.now.values it (op_of it.op) result }
{
    match it.op {
        Op::Field => Some(Projection::Field(it.b >> 16, it.b & 0xffff)),
        Op::Element => Some(Projection::Element(operand_of(store, homes, it.b))),
        Op::Further => Some(Projection::Further(operand_of(store, homes, it.b))),
        _ => None,
    }
}
