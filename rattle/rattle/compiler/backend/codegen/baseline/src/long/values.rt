// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! 128-bit values, as 16 bytes.

ghost { from Rattle.assembler.specs.Assembler use When };
ghost { from Rattle.x64_backend.specs.Bounds use CanAdd };
ghost { from Rattle.x64_backend.specs.Emits use Adds, Agrees, Emits };
ghost { from Rattle.x64_backend.specs.Meaning use repr_from };
ghost { use Rattle.x64_refinement.specs.Internal.Codegen as spec };
ghost { use Rattle.x64_refinement.specs.Internal.Frame };
ghost { from Rattle.x64_refinement.specs.Internal.Frame use Plan };

use crate::codegen::Codegen;
use crate::frame::{Repr, plus};
use assembler::Register::Rax;
use assembler::{Address, Register};
use layout::Kind;
use mir::{IntTy, Ty};

#[inline(always)]
pub fn is_long(pass: &Codegen<'_>, repr: Repr) -> bool
    ensures {
        (plan : Plan) → Agrees plan pass.now → result ≡ Frame.is_long plan.shapes (repr_from repr)
    }
{
    repr.is_long(pass.layouts())
}

pub fn is_signed(pass: &Codegen<'_>, repr: Repr) -> bool
    ensures {
        (plan : Plan)
        → Agrees plan pass.now
        → result ≡ Frame.is_signed_long plan.shapes (repr_from repr)
    }
{
    let Repr::Fixed(_, shape) = repr else {
        return false;
    };
    matches!(
        pass.layouts().kind(shape),
        Kind::Scalar(Ty::Int(IntTy::I128))
    )
}

/// Any other constant that is kept as bytes is uninitialized.
pub fn write_constant(pass: &mut Codegen<'_>, repr: Repr, to: Address, number: u128)
    requires { CanAdd to 8 }
    ensures {
        Emits pass.old pass.new
          λ plan. When (Frame.is_long plan.shapes (repr_from repr)) (spec.WriteLong to number)
    }
{
    if is_long(pass, repr) {
        write_long(pass, to, number);
    }
}

/// Loads eight of its bytes.
pub fn load_constant(pass: &mut Codegen<'_>, repr: Repr, to: Register, number: u128, offset: u32)
    ensures {
        Emits pass.old pass.new λ plan.
          When
            (Frame.is_long plan.shapes (repr_from repr))
            (spec.LoadWord to (spec.word_at number offset))
    }
{
    if is_long(pass, repr) {
        pass.load_word(to, word_at(number, offset));
    }
}

fn write_long(pass: &mut Codegen<'_>, to: Address, number: u128)
    requires { CanAdd to 8 }
    ensures { Adds pass.old pass.new (spec.WriteLong to number) }
{
    pass.load_word(Rax, word_at(number, 0));
    pass.store(plus(to, 0), Rax);
    pass.load_word(Rax, word_at(number, 8));
    pass.store(plus(to, 8), Rax);
}

/// Eight of a number's bytes.
pub fn word_at(number: u128, offset: u32) -> u64
    ensures { result ≡ spec.word_at number offset }
{
    if offset == 0 {
        (number % 0x1_0000_0000_0000_0000) as u64
    } else {
        (number / 0x1_0000_0000_0000_0000) as u64
    }
}
