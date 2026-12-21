// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What kind of instruction an operation makes.

ghost { from Rattle.flat.specs.Internal.Code.Control use gives_no_value, reads_list };
ghost { from Rattle.flat.specs.Internal.Code.Lending use turns };
ghost { from Rattle.specializer.specs.Internal.Tables use op_of };
ghost { from Rattle.specializer_rules.specs.Source use closes };
ghost { from RattleSpecializer.Code use is_address, reads_a, reads_b };

use specializer::code::Op;

#[inline(always)]
#[total]
pub fn gives_no_value(op: Op) -> bool
    ensures { result ≡ gives_no_value (op_of op) }
{
    matches!(
        op,
        Op::Nothing | Op::Set | Op::Store | Op::Exit | Op::Return | Op::Abort(_) | Op::Unreachable
    )
}

#[inline(always)]
#[total]
pub fn closes(op: Op) -> bool
    ensures { result ≡ closes (op_of op) }
{
    matches!(
        op,
        Op::EndStorage | Op::EndBlock | Op::EndLoop | Op::Case | Op::EndSwitch
    )
}

#[inline(always)]
#[total]
pub fn reads_b(op: Op) -> bool
    ensures { result ≡ reads_b (op_of op) }
{
    matches!(
        op,
        Op::Binary(_) | Op::WithAddr | Op::Element | Op::Further | Op::Store
    )
}

#[inline(always)]
#[total]
pub fn reads_a(op: Op) -> bool
    ensures { result ≡ reads_a (op_of op) }
{
    reads_b(op)
        || matches!(
            op,
            Op::Unary(_)
                | Op::Cast
                | Op::TruncatingCast
                | Op::Addr
                | Op::Extract
                | Op::VariantOf
                | Op::Field
                | Op::Load
                | Op::VariantAt
                | Op::Set
                | Op::Return
                | Op::Switch
        )
}

#[inline(always)]
#[total]
pub fn is_address(op: Op) -> bool
    ensures { result ≡ is_address (op_of op) }
{
    matches!(op, Op::Field | Op::Element | Op::Further)
}

#[inline(always)]
#[total]
pub fn turns(op: Op) -> bool
    ensures { result ≡ turns (op_of op) }
{
    matches!(op, Op::Loop | Op::Return)
}

#[inline(always)]
#[total]
pub fn reads_list(op: Op) -> bool
    ensures { result ≡ reads_list (op_of op) }
{
    matches!(op, Op::Construct | Op::Call | Op::Other)
}
