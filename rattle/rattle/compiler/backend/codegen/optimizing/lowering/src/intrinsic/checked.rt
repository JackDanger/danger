// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Operators on 128 bits that give the wrapped result and a flag.

ghost { from Prim.Native.Nat use suc };
ghost { from Rattle.mir.specs.Meaning use operand_of, wide_op_of };
ghost { from Rattle.to_mid.specs.Internal.Builtins.Intrinsics use IsLongOperand, SetsChecked };
ghost {
  from Rattle.to_mid.specs.Internal.Existing use
    Has, HasLong, IsSet as IsSet_, Knows, Stays, named_by
};
ghost { from Rattle.to_mid.specs.Internal.Shaped use IsSized };
ghost { from Rattle.to_mid.specs.Internal.Statements use LowersStatement };
ghost { use Rattle.to_mid.specs.Internal.Words.Long as Halves };
ghost { use RattleLanguage.Syntax as Mir };
ghost { from RattleLemmas.Options use IfSome };

use crate::builder::{Word, word};
use crate::function::Lowering;
use crate::operator::long::{Long, checked};
use crate::place::{address, storage};
use crate::scalar::Scalar;
use crate::{Declined, value};
use ids::Class;
use mid::BinOp;
use mir::{Local, Operand, WideOp};

/// Whether it is signed, if it has 128 bits.
pub(super) fn long_type(pass: &Lowering<'_>, operand: Operand) -> Option<bool>
    requires { Knows pass.now (named_by operand) }
    ensures { IfSome result (IsLongOperand pass.now operand) }
{
    match pass.scalar(pass.type_of(operand)) {
        Some(Scalar::Long(signed)) => Some(signed),
        _ => None,
    }
}

fn operator(op: WideOp) -> Option<BinOp>
    ensures { result ≡ Halves.flagged op }
{
    match op {
        WideOp::OverflowingAdd => Some(BinOp::Add),
        WideOp::OverflowingSub => Some(BinOp::Sub),
        WideOp::OverflowingMul => Some(BinOp::Mul),
        _ => None,
    }
}

pub(super) fn overflowing<level l>(
    pass: &mut Lowering<'_>,
    local: Local,
    op: WideOp,
    signed: bool,
    left: Operand,
    right: Operand,
)
where
    l >= 1,
    logic l
    requires exist {
        IsSet_ pass.old
        × Knows pass.old (suc local)
        × Knows pass.old (named_by left)
        × IsSized pass.old left
        × Knows pass.old (named_by right)
        × IsSized pass.old right
    }
    requires given { IsLongOperand pass.old left signed }
    ensures value {
        (ty : Mir.Ty)
        → LowersStatement pass.old pass.new (
            Mir.assign local
              (Mir.intrinsic (Mir.wide (wide_op_of op) ty) [ operand_of left, operand_of right ]))
    }
    ensures exists { Stays pass.old pass.new }
{
    let Some(operator) = operator(op) else {
        pass.out.decline(Declined::Long);
        return;
    };
    let first = pass.long(left);
    let second = pass.long(right);
    let (wrapped, flag) = checked::overflowing(&mut pass.out, operator, signed, first, second);
    set(pass, local, wrapped, flag);
}

/// The copies are in no register of the local's.
fn set<level l>(pass: &mut Lowering<'_>, local: Local, wrapped: Long, flag: Word)
where
    l >= 1,
    logic l
    requires {
        IsSet_ pass.old
        × HasLong pass.old.out wrapped
        × Has pass.old.out flag
        × Knows pass.old (suc local)
    }
    ensures value { SetsChecked pass.old pass.new local wrapped flag }
    ensures exists { Stays pass.old pass.new }
{
    let shape = pass.shape_of(Operand::Copy(local));
    if !address::has_fields(pass.layouts, shape, 0, 2) {
        pass.out.decline(Declined::IllTyped);
        return;
    }

    let low = word(pass.out.copy(Class::Int, wrapped.low));
    let high = word(pass.out.copy(Class::Int, wrapped.high));
    let bit = word(pass.out.copy(Class::Int, flag));
    let number = value::from_words(&mut pass.out, &[low, high], 16);
    let flags = value::from_words(&mut pass.out, &[bit, bit], 16);
    let fields = [number.slice(0, 16), flags.slice(0, 1)];
    storage::construct_from(pass, local, shape, 0, &fields);
}
