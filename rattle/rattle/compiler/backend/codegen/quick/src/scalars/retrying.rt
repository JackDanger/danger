// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `fetch` that x86 has no instruction for: a load, and then exchanges until one succeeds.

ghost { from Rattle.flat.specs.Internal.Flow use KeepsFlow };
ghost { from Rattle.flat.specs.Internal.Holding use IsBacked, StaysListedWith, ValuesExist };
ghost { from Rattle.flat.specs.Internal.Operating.Actions use WritesAnyAction, retried_by };
ghost { from Rattle.flat.specs.Internal.Types use IsType };
ghost { from Rattle.mir.specs.Types.OperatorIntrinsic use Intrinsic };

use crate::data::{Lowerer, Type};
use crate::fold::bytes;
use flat_ir::*;
use mir::{BinaryOp, Intrinsic};

/// The operator on words, if this is such a `fetch`.
pub fn operator(intrinsic: &Intrinsic<'_>) -> Option<u8>
    ensures { result ≡ retried_by intrinsic.now }
{
    match intrinsic {
        Intrinsic::Fetch(BinaryOp::BitAnd, ..) => Some(AND),
        Intrinsic::Fetch(BinaryOp::BitOr, ..) => Some(OR),
        Intrinsic::Fetch(BinaryOp::BitXor, ..) => Some(XOR),
        _ => None,
    }
}

/// Gives the old value.
pub fn fetch<level l>(l: &mut Lowerer, operator: u8, accessed: Type, values: [Value; 6]) -> Value
where
    l >= 1,
    logic l
    requires exist { IsBacked l.old × ValuesExist l.old values }
    requires sized { IsType accessed }
    ensures meaning {
        (count : ℕ) (name : Intrinsic)
        → retried_by name ≡ Some operator
        → WritesAnyAction l.old l.new values count name accessed result
    }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if !accessed.is_scalar() {
        return l.decline();
    }
    let (width, pointer, operand) = (accessed.width(), values[0], values[1]);
    let (guess, again) = (l.b.variable(false), l.b.label());
    let loaded = l
        .b
        .push(op(Kind::Atomic, width, ATOMIC_LOAD, 8, pointer, ANY));
    let first = bytes::widen(&mut l.b, loaded, width, false);
    l.b.set(guess, first, false);

    l.b.start_loop(again);
    let old = l.b.get(guess);
    let new = l.b.push(op(Kind::Alu, 8, operator, 8, old, operand));
    let there = l.b.push(Op {
        c: new,
        ..op(Kind::Atomic, width, COMPARE_SWAP, 8, pointer, old)
    });
    let found = bytes::widen(&mut l.b, there, width, false);
    l.b.set(guess, found, false);
    l.b.branch(NOT_EQUAL, 8, found, old, again);
    l.b.end_loop(again);
    l.b.get(guess)
}
