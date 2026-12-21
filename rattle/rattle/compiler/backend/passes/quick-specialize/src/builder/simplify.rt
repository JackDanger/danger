// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Instructions whose values are at hand.

ghost {
  from Rattle.specializer.specs.Internal.Building use
    AddsNoLeaf, AddsRow, CanAppend, DoesIf, ExistsIn, IsClosedNumber, IsMeasure, IsProduct, IsWhole,
    KeepsKnowledge, StaysWhole, listed_in
};
ghost { from Rattle.specializer.specs.Internal.Folding use IsFoldable, IsIntegerOf, IsOperandOf };
ghost { from Rattle.specializer.specs.Internal.Simplifying use Tries };
ghost { from Rattle.specializer.specs.Internal.Tables use HasFlags, instruction_of };
ghost { from Rattle.specializer.types use code-Op as Kind };
ghost { from Rattle.specializer_rules.specs.Moves use Assigned };
ghost { from RattleLemmas.Options use IfSome };

use crate::builder::{Builder, memory};
use crate::code::{CONSTANT, Constant, Instruction, Op, Value, instruction};
use crate::builder::fold::Integer;
use crate::table::NONE;
use crate::terms::{BYTE, TAG, TermId, USIZE, fields, own, scalar};
use mir::{BinaryOp, Mode, Operand};

#[inline]
#[never_panics]
pub(crate) fn look_into<level l>(b: &mut Builder<'_>, new: Instruction) -> Option<Value>
where
    l >= 1,
    logic l
    requires {
        IsWhole b.old × CanAppend b.old new × ((new.op ≡ Kind.Extract) ⊎ (new.op ≡ Kind.VariantOf))
    }
    ensures tries { Tries b.old b.new new result }
    ensures whole { StaysWhole b.old b.new (listed_in result) }
{
    if let Op::VariantOf = new.op {
        let variant = memory::variant_of(b, new.a);
        return if variant == NONE {
            None
        } else {
            Some(b.store.constant(TAG, variant as u64))
        };
    }
    let whole = b.source(new.a);
    let Op::Construct = whole.op else {
        return None;
    };
    let index = new.b & 0xffff;
    if whole.c == new.b >> 16 && index < whole.b {
        Some(b.store.lists.later(whole.a, index))
    } else {
        None
    }
}

#[never_panics]
pub(crate) fn fold<level l>(b: &mut Builder<'_>, new: Instruction) -> Option<Value>
where
    l >= 1,
    logic l
    requires { IsWhole b.old × CanAppend b.old new × IsFoldable new.op }
    ensures tries { Tries b.old b.new new result }
    ensures whole { StaysWhole b.old b.new (listed_in result) }
{
    let (integer, a) = (integer_of(new.c)?, operand_of(b, new.a)?);
    let folded = match new.op {
        Op::Binary(op) => integer.binary(op, a, operand_of(b, new.b)?)?,
        Op::Unary(op) => integer.unary(op, a)?,
        _ => integer.cast(integer_of(new.ty)?, a)?,
    };
    let Operand::Constant(ty, bits) = folded else {
        return Some(new.a);
    };
    let ty = own::own_type(&b.terms, ty);
    Some(b.store.constant(ty, bits))
}

#[never_panics]
fn integer_of(ty: TermId) -> Option<Integer>
    ensures { IfSome result (IsIntegerOf ty) }
{
    Integer::of(scalar(ty)?)
}

#[never_panics]
fn operand_of(b: &Builder<'_>, value: Value) -> Option<Operand>
    requires { ExistsIn b.now value }
    ensures { IfSome result (IsOperandOf b.now value) }
{
    if value < CONSTANT {
        return Some(Operand::Copy(value));
    }
    let constant = b.constant_at(value)?;
    Some(Operand::Constant(scalar(constant.ty)?, constant.bits))
}

/// Recognizes `with_addr(pointer, addr(pointer) + count * size_of::<T>())`.
#[never_panics]
pub(crate) fn further<level l>(b: &mut Builder<'_>, new: Instruction) -> Option<Value>
where
    l >= 1,
    logic l
    requires { IsWhole b.old × CanAppend b.old new × (new.op ≡ Kind.WithAddr) }
    ensures tries { Tries b.old b.new new result }
    ensures whole { StaysWhole b.old b.new (listed_in result) }
{
    let sum = b.source(new.b);
    let Op::Binary(BinaryOp::Add(Mode::Strict)) = sum.op else {
        return None;
    };
    let address = b.source(sum.a);
    if !matches!(address.op, Op::Addr) || address.a != new.a {
        return None;
    }
    // Any other offset is a count of bytes.
    let (count, ty) = scaled(b, sum.b).unwrap_or((sum.b, BYTE));
    Some(b.out.push(instruction(Op::Further, ty, new.a, count, ty)))
}

#[never_panics]
fn scaled(b: &Builder<'_>, bytes: Value) -> Option<(Value, TermId)>
    requires { IsWhole b.now × ExistsIn b.now bytes }
    ensures { IfSome result λ it. IsProduct b.now bytes it.0 it.1 }
{
    let product = b.source(bytes);
    let Op::Binary(BinaryOp::Mul(Mode::Strict)) = product.op else {
        return None;
    };
    let size = b.source(product.b);
    let ty = match size.op {
        Op::SizeOf => size.c,
        _ if product.b >= CONSTANT => b.constant_at(product.b)?.size_of,
        _ => NONE,
    };
    if ty == NONE {
        None
    } else {
        Some((product.a, ty))
    }
}

/// For a `SizeOf`, an `AlignOf` or a `ConstValue` of a closed term.
#[never_panics]
pub(crate) fn measure<level l>(b: &mut Builder<'_>, new: Instruction) -> Value
where
    l >= 1,
    logic l
    requires {
        IsWhole b.old
        × HasFlags new
        × IsMeasure new
        × IsClosedNumber b.old new
        × (new.c < length b.old.terms.nodes)
    }
    ensures whole { StaysWhole b.old b.new [ result ] }
    ensures does {
        DoesIf
          (HasFlags new × IsMeasure new × IsClosedNumber b.old new)
          b.old b.new
          (2 ^ 32)
          λ scene old now. Assigned scene old now (instruction_of new) result
    }
    ensures adds { IsMeasure new → AddsRow b.old b.new new result }
    ensures no_leaf { IsMeasure new → AddsNoLeaf b.old b.new }
    ensures keeps { KeepsKnowledge b.old b.new }
    ensures is_reachable { b.new.is_reachable ≡ b.old.is_reachable }
{
    if let Op::ConstValue = new.op {
        let number = b.terms.number(new.c);
        return b.store.constant(USIZE, number);
    }
    match (fields::layout(&mut b.terms, new.c), new.op) {
        (Some((bits, _)), Op::SizeOf) => b.store.constants.push(Constant {
            bits,
            ty: USIZE,
            size_of: new.c,
        }) | CONSTANT,
        (Some((_, align)), _) => b.store.constant(USIZE, align),
        (None, _) => b.out.push(new),
    }
}
