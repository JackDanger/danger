// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Reads operands, places and the rvalues that have instructions of their own.

ghost { from Rattle.mir.specs.Meaning use operand_of, place_of, rvalue_of, ty_of };
ghost { from Rattle.specializer.specs.Internal.Building use ExistsIn, listed_in, row_of };
ghost {
  from Rattle.specializer.specs.Internal.Decoding use
    CanExtend, CanStep, Extended, FindsRow, GivesIfAny, GivesList, GivesOperand, IsFairValue, IsFit,
    IsLastList, IsListRead, IsPartType, IsPlaceType, IsPointed, IsReached, IsRead, IsStepOf,
    IsVariableType, NamedBefore, NamesPart, PushesStep, ReadsWholePlace, SameCounts, Step,
    TakesStep, has_row
};
ghost { from Rattle.specializer.specs.Internal.Tables use flags_of, op_of };
ghost {
  from Rattle.specializer.specs.Internal.Terms.Steps use HasTable, IsTermIfFound, Leaves, Steps
};
ghost { from Rattle.specializer.specs.Internal.Terms.Table use graph_of };
ghost { from Rattle.specializer_rules.specs.Decoded use ReadsList, ReadsOperand };
ghost { use RattleLanguage.Syntax };
ghost { from RattleLemmas.Options use IfSome };
ghost { from std.List use map };

use super::{Decoder, named_term, type_term};
use crate::builder::{Builder, memory};
use crate::code::{FOLDS, Instruction, Op, REACHED, UNIT_VALUE, Value, instruction};
use crate::mapping::is_unaligned;
use crate::table::{NONE, Span};
use crate::terms::{SCALAR_COUNT, TermId, Terms, fields};
use mir::{Intrinsic, List, Operand, Place, Projection, Rvalue, Ty};

/// The type of each half of a wide constant.
const WORD: TermId = 12;

/// Gives nothing for one that has no instruction of its own.
#[inline]
#[never_panics]
pub(super) fn read_rvalue<level l>(
    b: &mut Builder<'_>,
    d: &mut Decoder,
    rvalue: &Rvalue<'_>,
    ty: TermId,
) -> Option<Value>
where
    l >= 1,
    logic l
    requires { CanExtend b.old }
    ensures whole { Extended [] b.old b.new (listed_in result) }
    ensures targets { d.new.targets ≡ d.old.targets }
    ensures counts { SameCounts b.old b.new d.old d.new }
    ensures step {
        Step
          (IsVariableType b.old ty)
          (IfSome result (IsFairValue b.new d.new))
          b.old b.new d.old d.new
          (GivesIfAny (rvalue_of rvalue.now) ty result)
    }
    ensures is_reachable { b.new.is_reachable ≡ b.old.is_reachable }
    ensures some { ¬ (result ≡ None) → has_row (rvalue_of rvalue.now) ≡ true }
    ensures none {
        result ≡ None → (b.new ≡ b.old) × (d.new ≡ d.old) × (has_row (rvalue_of rvalue.now) ≡ false)
    }
{
    let new = match rvalue {
        Rvalue::Operand(a) => return Some(read_operand(b, d, *a)),
        Rvalue::Unary(op, own, a) => read_unary(b, d, Op::Unary(*op), ty, *a, *own),
        Rvalue::Cast(from, to, a) => {
            let to = type_term(&b.terms, d, *to);
            read_unary(b, d, Op::Cast, to, *a, *from)
        }
        Rvalue::TruncatingCast(from, to, a) => {
            let to = type_term(&b.terms, d, *to);
            read_unary(b, d, Op::TruncatingCast, to, *a, *from)
        }
        Rvalue::Binary(op, own, left, right) => {
            let (left, right) = (read_operand(b, d, *left), read_operand(b, d, *right));
            instruction(
                Op::Binary(*op),
                ty,
                left,
                right,
                type_term(&b.terms, d, *own),
            )
        }
        Rvalue::Construct(_, variant, fields) => {
            let list = read_list(b, d, fields.clone());
            instruction(Op::Construct, ty, list.start, list.len, *variant)
        }
        Rvalue::Extract(a, variant, index) => {
            instruction(
                Op::Extract,
                ty,
                read_operand(b, d, *a),
                field_key(d, *variant, *index),
                0,
            )
        }
        Rvalue::VariantOf(a) => instruction(Op::VariantOf, ty, read_operand(b, d, *a), 0, 0),
        Rvalue::AddressOf(place) => return Some(read_place(b, d, place, false).0),
        Rvalue::Load(place) => {
            if is_unaligned(place) {
                return None;
            }
            let (address, own) = read_place(b, d, place, true);
            return Some(memory::access(b, instruction(Op::Load, ty, address, 0, own)));
        }
        Rvalue::VariantAt(place) => {
            let (address, own) = read_place(b, d, place, true);
            return Some(memory::access(b, instruction(Op::VariantAt, ty, address, 0, own)));
        }
        Rvalue::SizeOf(own) => instruction(Op::SizeOf, ty, 0, 0, type_term(&b.terms, d, *own)),
        Rvalue::AlignOf(own) => instruction(Op::AlignOf, ty, 0, 0, type_term(&b.terms, d, *own)),
        Rvalue::ConstValue(index) => instruction(
            Op::ConstValue,
            ty,
            0,
            0,
            named_term(&b.terms, d, Ty::Term(*index)),
        ),
        Rvalue::Intrinsic(Intrinsic::Addr, operands) => {
            let list = read_list(b, d, operands.clone());
            if list.len < 1 {
                d.is_supported = false;
                return Some(UNIT_VALUE);
            }
            instruction(Op::Addr, ty, b.store.lists.item(list.start), 0, 0)
        }
        Rvalue::Intrinsic(Intrinsic::WithAddr, operands) => {
            let list = read_list(b, d, operands.clone());
            if list.len < 2 {
                d.is_supported = false;
                return Some(UNIT_VALUE);
            }
            instruction(
                Op::WithAddr,
                ty,
                b.store.lists.item(list.start),
                b.store.lists.item(list.start + 1),
                0,
            )
        }
        _ => return None,
    };
    Some(b.emit(new))
}

#[inline]
#[never_panics]
fn read_unary<level l>(
    b: &mut Builder<'_>,
    d: &mut Decoder,
    op: Op,
    ty: TermId,
    operand: Operand,
    own: Ty,
) -> Instruction
where
    l >= 1,
    logic l
    requires { CanExtend b.old }
    ensures whole { Extended [] b.old b.new [ result.a ] }
    ensures targets { d.new.targets ≡ d.old.targets }
    ensures counts { SameCounts b.old b.new d.old d.new }
    ensures step {
        Step Unit
          (IsRead b.old b.new d.new result.a × IsFit b.new d.new result.c)
          b.old b.new d.old d.new
          (FindsRow (operand_of operand) (ty_of own) result)
    }
    ensures is_reachable { b.new.is_reachable ≡ b.old.is_reachable }
    ensures row { result ≡ row_of op (flags_of (op_of op)) ty result.a 0 result.c }
{
    instruction(
        op,
        ty,
        read_operand(b, d, operand),
        0,
        type_term(&b.terms, d, own),
    )
}

#[inline]
#[never_panics]
fn field_key(d: &mut Decoder, variant: u32, index: u32) -> u32
    ensures same { d.new ≡ record d.old { is_supported = d.new.is_supported } }
    ensures key {
        d.new.is_supported ≡ true
        → (d.old.is_supported ≡ true) × (result / 2 ^ 16 ≡ variant) × (result % 2 ^ 16 ≡ index)
    }
{
    d.is_supported &= (variant <= 0xffff) & (index <= 0xffff);
    variant.wrapping_mul(0x1_0000).wrapping_add(index)
}

/// Its last step gives a value, unless it folds too.
#[inline]
#[never_panics]
pub(super) fn read_place<level l>(
    b: &mut Builder<'_>,
    d: &mut Decoder,
    place: &Place<'_>,
    last_folds: bool,
) -> (Value, TermId)
where
    l >= 1,
    logic l
    requires { CanExtend b.old }
    ensures whole { Extended [] b.old b.new [ result.0 ] }
    ensures targets { d.new.targets ≡ d.old.targets }
    ensures counts { SameCounts b.old b.new d.old d.new }
    ensures step {
        Step Unit
          (IsPointed b.new d.new last_folds result)
          b.old b.new d.old d.new
          (ReadsWholePlace (place_of place.now) last_folds result (graph_of b.new.terms))
    }
    ensures is_reachable { b.new.is_reachable ≡ b.old.is_reachable }
{
    let (mut address, mut ty) = (
        read_operand(b, d, place.pointer),
        type_term(&b.terms, d, place.ty),
    );
    let mut projections = place.projections.clone();
    while let Some(projection) = projections.next() {
        let folds = last_folds || projections.len() != 0;
        let step = read_step(b, d, address, ty, projection, folds);
        address = step.0;
        ty = step.1;
    }
    (address, ty)
}

#[inline]
#[never_panics]
fn read_step<level l>(
    b: &mut Builder<'_>,
    d: &mut Decoder,
    address: Value,
    ty: TermId,
    projection: Projection,
    folds: bool,
) -> (Value, TermId)
where
    l >= 1,
    logic l
    requires { CanExtend b.old × ExistsIn b.old address × IsPlaceType b.old d.old ty }
    ensures whole { Extended [] b.old b.new [ result.0 ] }
    ensures ty { IsPlaceType b.new d.new result.1 }
    ensures targets { d.new.targets ≡ d.old.targets }
    ensures counts { SameCounts b.old b.new d.old d.new }
    ensures step {
        Step
          (IsPointed b.old d.old true (address, ty))
          (IsPointed b.new d.new folds result)
          b.old b.new d.old d.new
          (TakesStep projection
            (address, ty)
            folds result
            (graph_of b.old.terms)
            (graph_of b.new.terms))
    }
    ensures is_reachable { b.new.is_reachable ≡ b.old.is_reachable }
{
    match projection {
        Projection::Field(variant, index) => {
            let key = field_key(d, variant, index);
            push_step(
                b,
                d,
                instruction(Op::Field, REACHED, address, key, ty),
                folds,
            )
        }
        Projection::Element(index) => {
            let index = read_operand(b, d, index);
            push_step(
                b,
                d,
                instruction(Op::Element, REACHED, address, index, ty),
                folds,
            )
        }
        Projection::Further(count) => {
            let count = read_operand(b, d, count);
            push_step(
                b,
                d,
                instruction(Op::Further, REACHED, address, count, ty),
                folds,
            )
        }
        Projection::Unaligned => {
            d.is_supported = false;
            (UNIT_VALUE, ty)
        }
    }
}

#[inline]
#[never_panics]
fn push_step<level l>(
    b: &mut Builder<'_>,
    d: &mut Decoder,
    mut step: Instruction,
    folds: bool,
) -> (Value, TermId)
where
    l >= 1,
    logic l
    requires { CanExtend b.old × IsStepOf b.old step × IsPlaceType b.old d.old step.c }
    ensures whole { Extended [] b.old b.new [ result.0 ] }
    ensures ty { IsPlaceType b.new d.new result.1 }
    ensures targets { d.new.targets ≡ d.old.targets }
    ensures counts { SameCounts b.old b.new d.old d.new }
    ensures step {
        Step
          (CanStep b.old d.old step)
          (IsPointed b.new d.new folds result)
          b.old b.new d.old d.new
          (PushesStep step folds result (graph_of b.old.terms) (graph_of b.new.terms))
    }
    ensures is_reachable { b.new.is_reachable ≡ b.old.is_reachable }
{
    step.ty = name_reached(b, d, step);
    if folds {
        step.flags |= FOLDS;
    }
    (b.out.push(step), step.ty)
}

/// A function with parameters leaves it to the walk.
#[inline]
#[never_panics]
fn name_reached<level l>(b: &mut Builder<'_>, d: &mut Decoder, step: Instruction) -> TermId
where
    l >= 1,
    logic l
    requires { CanExtend b.old × IsPlaceType b.old d.old step.c }
    ensures whole { Extended [] b.old b.new [] }
    ensures ty { IsPlaceType b.new d.new result }
    ensures targets { d.new.targets ≡ d.old.targets }
    ensures counts { SameCounts b.old b.new d.old d.new }
    ensures step {
        Step
          (CanStep b.old d.old step)
          (IsPartType b.new d.new result)
          b.old b.new d.old d.new
          (NamesPart step result (graph_of b.old.terms) (graph_of b.new.terms))
    }
    ensures same { b.new ≡ record b.old { terms = b.new.terms } }
    ensures found { ¬ (result ≡ 4294967295) }
{
    if !d.is_closed || !d.is_supported {
        return REACHED;
    }
    let ty = reached(&mut b.terms, step);
    if ty == NONE {
        d.is_supported = false;
        return REACHED;
    }
    ty
}

/// The type after a step from a closed type.
#[inline]
#[never_panics]
pub(crate) fn reached(terms: &mut Terms<'_>, step: Instruction) -> TermId
    requires term { IsTermIfFound terms.old step.c }
    requires table { HasTable terms.old }
    ensures steps {
        Steps terms.old terms.new
          λ declarations. IsReached declarations terms.old terms.new step result
    }
    ensures leaves { Leaves terms.old terms.new }
    ensures pending { terms.new.pending ≡ terms.old.pending }
    ensures is_term { IsTermIfFound terms.new result }
{
    match step.op {
        Op::Field => fields::field(terms, step.c, step.b / 0x1_0000, step.b % 0x1_0000),
        Op::Element => fields::element(terms, step.c),
        _ => step.c,
    }
}

#[inline]
#[never_panics]
pub(super) fn read_list<level l>(
    b: &mut Builder<'_>,
    d: &mut Decoder,
    mut operands: List<'_, Operand>,
) -> Span
where
    l >= 1,
    logic l
    requires { CanExtend b.old }
    ensures whole { GivesList b.old b.new }
    ensures targets { d.new.targets ≡ d.old.targets }
    ensures counts { SameCounts b.old b.new d.old d.new }
    ensures step {
        Step Unit
          (IsListRead b.old b.new d.new result.start result.len)
          b.old b.new d.old d.new
          λ scene source _ old new.
            ReadsList scene source old new (map operand_of operands) result.start result.len
    }
    ensures is_reachable { b.new.is_reachable ≡ b.old.is_reachable }
    ensures span { IsLastList b.old b.new result }
    ensures short { length b.new.store.lists < 2 ^ 32 }
{
    let start = b.store.lists.len();
    while let Some(operand) = operands.next() {
        let value = read_operand(b, d, operand);
        b.store.lists.push(value);
    }
    b.store.lists.since(start)
}

#[inline]
#[never_panics]
pub(super) fn read_operand<level l>(b: &mut Builder<'_>, d: &mut Decoder, operand: Operand) -> Value
where
    l >= 1,
    logic l
    requires { CanExtend b.old }
    ensures whole { GivesOperand b.old b.new result }
    ensures targets { d.new.targets ≡ d.old.targets }
    ensures counts { SameCounts b.old b.new d.old d.new }
    ensures step {
        Step Unit
          (IsRead b.old b.new d.new result)
          b.old b.new d.old d.new
          λ scene source _ old new. ReadsOperand scene source old new (operand_of operand) result
    }
    ensures is_reachable { b.new.is_reachable ≡ b.old.is_reachable }
    ensures lists { b.new.store.lists ≡ b.old.store.lists }
    ensures mentions { d.new.mentions ≡ d.old.mentions }
    ensures named { NamedBefore d.old d.new }
    ensures is_there {
        (local : _)
        → operand_of operand ≡ Syntax.copy local
        → d.new.is_supported ≡ true
        → local < length b.old.variables
    }
{
    match operand {
        Operand::Copy(local) if local < b.variables.len() => b.get(local),
        Operand::Copy(_) => {
            d.is_supported = false;
            UNIT_VALUE
        }
        Operand::Constant(ty, bits) => read_constant(b, d, ty, bits, 0),
        Operand::WideConstant(ty, bits) => read_constant(
            b,
            d,
            ty,
            (bits & u64::MAX as u128) as u64,
            (bits >> 64) as u64,
        ),
    }
}

#[never_panics]
fn read_constant<level l>(
    b: &mut Builder<'_>,
    d: &mut Decoder,
    ty: Ty,
    low: u64,
    high: u64,
) -> Value
where
    l >= 1,
    logic l
    requires { CanExtend b.old }
    ensures whole { GivesOperand b.old b.new result }
    ensures targets { d.new.targets ≡ d.old.targets }
    ensures counts { SameCounts b.old b.new d.old d.new }
    ensures step {
        Step Unit
          (IsRead b.old b.new d.new result)
          b.old b.new d.old d.new
          λ scene source _ old new.
            ReadsOperand scene source old new
              (Syntax.constant (ty_of ty) (low + 2 ^ 64 * high))
              result
    }
    ensures is_reachable { b.new.is_reachable ≡ b.old.is_reachable }
    ensures lists { b.new.store.lists ≡ b.old.store.lists }
    ensures mentions { d.new.mentions ≡ d.old.mentions }
    ensures named { NamedBefore d.old d.new }
{
    let ty = type_term(&b.terms, d, ty);
    if ty < SCALAR_COUNT && high == 0 {
        return b.store.constant(ty, low);
    }
    let (low, high) = (b.store.constant(WORD, low), b.store.constant(WORD, high));
    b.out.push(instruction(Op::Literal, ty, low, high, 0))
}
