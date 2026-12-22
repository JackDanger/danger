// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Sends a statement on vectors the quick way or the slow one.

ghost { from Rattle.flat.specs.Internal.Code.Computing use ComputesIf };
ghost { from Rattle.flat.specs.Internal.Code.Entries use GoesOn, GoesOnTo, HoldsExisting };
ghost { from Rattle.flat.specs.Internal.Code.Others use CopiesAs, IsCopy };
ghost { from Rattle.flat.specs.Internal.Code.Reading use both };
ghost {
  from Rattle.flat.specs.Internal.Code.Sized use IsFitting, KeepsValues, NamesType, TablesFit
};
ghost {
  from Rattle.flat.specs.Internal.Code.Vectors use
    HasSides, ListsSide, Looks, OfTerm, form_of, sized
};
ghost { from Rattle.flat.specs.Internal.Flow use KeepsFlow };
ghost { from Rattle.flat.specs.Internal.Operating.Listed use HasWork };
ghost { from Rattle.flat.specs.Internal.Operating.Sides use Describes, SideExists };
ghost { from Rattle.flat.specs.Internal.Types use IsType };
ghost { from Rattle.flat.types use lanes-Work as Work };
ghost { from Rattle.mir.specs.Meaning use vector_op_of };
ghost { from Rattle.mir.types use ty-IntTy as IntTy, ty-Ty as Ty };
ghost { from Rattle.specializer.types use code-Op as Op };
ghost { from RattleLemmas.Tests use IsTrue };

use crate::data::{Datum, Type, WORD};
use crate::from_code::{Reader, listed, lists, values, vectors};
use crate::lanes;
use crate::lanes::sides::{NO_SIDE, Side, Sides};
use crate::lanes::tasks::{Task, bytes_of, is_quick, task_of};
use crate::lanes::{Work, sides, slow};
use flat_ir::VECTOR_BYTES;
use mir::{IntTy, Ty, VectorOp};
use specializer::Written;
use specializer::code::Instruction;
use specializer::terms::{SCALAR_COUNT, TermId};

pub fn operation<level l>(
    r: &mut Reader,
    s: &mut Written<'_, '_>,
    it: Instruction,
    ty: Type,
    position: u32,
    op: VectorOp<'_>,
) -> Datum
where
    l >= 1,
    logic l
    requires exist { HoldsExisting r.old × IsType ty }
    requires inside { IsFitting r.old s.old position it × (it.op ≡ Op.Other) }
    requires listed { HasWork (vector_op_of op) Work.Moves → 0 < it.b }
    ensures meaning {
        CopiesAs
          (both r.old s.old)
          (both r.new s.new)
          it position ty
          (form_of (vector_op_of op))
          result false
    }
    ensures exists { GoesOnTo r.old r.new result }
    ensures same { KeepsValues r.old s.old r.new s.new }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let work = lanes::work_of(&op);
    if let Work::Moves = work {
        return vectors::operation(r, s, it, ty, position, op, VECTOR_BYTES as u32);
    }
    let sides = sides_of(r, s, it, position);
    let bytes = bytes_of(sides);
    if is_quick(work, sides, bytes) {
        return vectors::operation(r, s, it, ty, position, op, bytes);
    }
    slowly(r, s, it, ty, position, op, sides)
}

fn slowly<level l>(
    r: &mut Reader,
    s: &mut Written<'_, '_>,
    it: Instruction,
    ty: Type,
    position: u32,
    op: VectorOp<'_>,
    sides: Sides,
) -> Datum
where
    l >= 1,
    logic l
    requires exist { HoldsExisting r.old × IsType ty }
    requires sides {
        SideExists r.old.l sides.made
        × SideExists r.old.l sides.a
        × SideExists r.old.l sides.b
        × SideExists r.old.l sides.c
    }
    requires inside { IsFitting r.old s.old position it × (it.op ≡ Op.Other) }
    ensures meaning {
        ComputesIf
          (both r.old s.old)
          (both r.new s.new)
          it position
          (λ source.
            IsCopy source it position ty (form_of (vector_op_of op))
            × HasSides source it sides)
          result false
    }
    ensures exists { GoesOnTo r.old r.new result }
    ensures same { KeepsValues r.old s.old r.new s.new }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let task = task_of(op);
    if let Task::Other = task {
        return WORD.at(r.l.decline());
    }
    lists::arguments(r, s, it, position, 0);
    slow::on_arguments(&mut r.l, task, ty, sides)
}

fn sides_of<level l>(
    r: &mut Reader,
    s: &mut Written<'_, '_>,
    it: Instruction,
    position: u32,
) -> Sides
where
    l >= 1,
    logic l
    requires exist { HoldsExisting r.old }
    requires inside { IsFitting r.old s.old position it × (it.op ≡ Op.Other) }
    ensures meaning {
        Looks (both r.old s.old) (both r.new s.new) λ source. HasSides source it result
    }
    ensures sides {
        SideExists r.new.l result.made
        × SideExists r.new.l result.a
        × SideExists r.new.l result.b
        × SideExists r.new.l result.c
    }
    ensures exists { GoesOn r.old r.new }
    ensures same { KeepsValues r.old s.old r.new s.new }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let made = side(r, s, it.ty);
    let a = side_at(r, s, it, position, 0, NO_SIDE);
    let b = side_at(r, s, it, position, 1, a);
    let c = side_at(r, s, it, position, 2, b);
    Sides { made, a, b, c }
}

/// Of this operand, if the instruction has so many.
fn side_at<level l>(
    r: &mut Reader,
    s: &mut Written<'_, '_>,
    it: Instruction,
    position: u32,
    index: u32,
    otherwise: Side,
) -> Side
where
    l >= 1,
    logic l
    requires exist { HoldsExisting r.old × SideExists r.old.l otherwise }
    requires inside { IsFitting r.old s.old position it × (it.op ≡ Op.Other) }
    ensures meaning {
        Looks (both r.old s.old) (both r.new s.new) λ source. ListsSide source it index result
    }
    ensures exists { SideExists r.new.l result × GoesOn r.old r.new }
    ensures same { KeepsValues r.old s.old r.new s.new }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    if index < it.b {
        let operand = listed(s, it.a + index);
        let term = vectors::type_of(r, s, operand);
        side(r, s, term)
    } else {
        otherwise
    }
}

fn side<level l>(r: &mut Reader, s: &mut Written<'_, '_>, term: TermId) -> Side
where
    l >= 1,
    logic l
    requires exist { HoldsExisting r.old }
    requires inside { TablesFit r.old s.old }
    requires named { NamesType r.old s.old term }
    ensures meaning {
        Looks (both r.old s.old) (both r.new s.new) λ source. OfTerm source term (Describes result)
    }
    ensures exists { SideExists r.new.l result × GoesOn r.old r.new }
    ensures same { KeepsValues r.old s.old r.new s.new }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    if term < SCALAR_COUNT {
        let written = specializer::terms::scalar(term).unwrap();
        let found = sides::of_scalar(&mut r.l, sized(written), 0);
        Side {
            is_plain: is_plain(written),
            ..found
        }
    } else {
        let shape = values::shape(r, s, term);
        sides::of_shape(&mut r.l, s.layouts(), shape)
    }
}

#[total]
fn is_plain(ty: Ty) -> bool
    ensures { IsTrue result → (own : IntTy) × (ty ≡ Ty.Int own) }
{
    matches!(ty, Ty::Int(_))
}

#[total]
fn sized(ty: Ty) -> Ty
    ensures { result ≡ sized ty }
{
    match ty {
        Ty::Usize => Ty::Int(IntTy::U64),
        Ty::Isize => Ty::Int(IntTy::I64),
        _ => ty,
    }
}
