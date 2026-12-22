// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Room for a whole vector, apart from every local.

ghost { from Rattle.assembler.specs.Assembler use Is, ◌▹◌ };
ghost {
  from Rattle.assembler.types use
    instruction-Instruction as Instruction, instruction-Register as Register,
    instruction-Source as Source
};
ghost { from Rattle.x64_backend.specs.Emits use Agrees, Emits, EmitsUsing };
ghost { from Rattle.x64_backend.specs.Meaning use repr_from };
ghost { from Rattle.x64_refinement.specs.Instructions use Rbp };
ghost { from Rattle.x64_refinement.specs.Internal.Codegen use Read };
ghost {
  from Rattle.x64_refinement.specs.Internal.Frame use Plan, above, below, deeper, local_repr
};
ghost { from Rattle.x64_refinement.specs.Internal.Intrinsic.Lanewise use lanes_depth };
ghost { use Rattle.x64_refinement.specs.Internal.Intrinsic.Vector as spec };
ghost { from RattleLemmas.Results use IfOk, OnOk };

use crate::codegen::Codegen;
use crate::frame::{Repr, at, padded};
use crate::refusal::Refusal;
use crate::vector::lanes::{Lanes, log_size, store_bytes};
use assembler::Instruction::*;
use assembler::Register::*;
use assembler::Source::{Mem, Reg};
use assembler::{Address, AluOp, Instruction, Register, ShiftOp, Source};
use mir::Local;

#[derive(Clone, Copy)]
pub struct Buffer {
    pub lanes: Lanes,
    /// The word that has its address.
    pub word: Address,
    pub ghost has_word: { word ≡ below Rbp (deeper (lanes_depth lanes.depth) 8 8) },
}

/// Finds room for a value of this vector's type.
pub fn find_buffer(pass: &mut Codegen<'_>, lanes: Lanes, local: Local) -> Result<Buffer, Refusal>
    requires { pass.old.depth ≡ lanes_depth lanes.depth }
    ensures emits {
        OnOk result (
          EmitsUsing pass.old pass.new
            (λ plan. spec.FindBuffer plan lanes.depth local (local_repr plan local)))
    }
    ensures lanes { IfOk result λ it. it.lanes ≡ lanes }
    ensures depth {
        OnOk result (
          (plan : Plan)
          → Agrees plan pass.old
          → pass.new.depth ≡ spec.buffer_depth plan lanes.depth (local_repr plan local))
    }
{
    let home = pass.local_home(local)?;
    let word = pass.temporary(8, 8)?;

    match home.repr {
        Repr::Fixed(size, _) => {
            let bytes = pass.temporary(padded(size), 8)?;
            pass.emit(Lea(Rax, bytes));
            pass.store(word, Rax);
        }
        // The prologue left room that ends where the vector's own bytes start.
        Repr::Open(_) => {
            pass.load_size(Rcx, home.repr)?;
            pass.emit(Mov(Rax, Mem(home.address)));
            pass.emit(Alu(AluOp::Sub, Rax, Reg(Rcx)));
            pass.store(word, Rax);
        }
        Repr::Unit | Repr::Scalar(_) => return Err(Refusal::IllTyped),
    }
    Ok(Buffer { lanes, word })
}

/// Leaves the address of the current lane there in a register.
pub fn in_buffer(pass: &mut Codegen<'_>, to: Register, buffer: Buffer, lane: Repr)
    ensures {
        Emits pass.old pass.new (λ plan. spec.InBuffer plan to buffer.lanes.depth (repr_from lane))
    }
{
    pass.emit(Mov(to, Mem(buffer.word)));
    pass.emit(Mov(Rcx, Mem(buffer.lanes.index)));
    pass.emit(ShiftImm(ShiftOp::Shl, Rcx, log_size(lane)));
    pass.emit(Alu(AluOp::Add, to, Reg(Rcx)));
}

/// Stores `rdx:rax` as the current lane.
pub fn keep_lane(pass: &mut Codegen<'_>, buffer: Buffer, lane: Repr)
    ensures {
        Emits pass.old pass.new (λ plan. spec.KeepLane plan buffer.lanes.depth (repr_from lane))
    }
{
    in_buffer(pass, Rdi, buffer, lane);
    store_bytes(pass, lane, at(Rdi, 0));
}

/// Assigns what it holds to a local.
pub fn read_buffer(pass: &mut Codegen<'_>, buffer: Buffer, local: Local) -> Result<(), Refusal>
    ensures {
        OnOk result (
          Emits pass.old pass.new λ plan.
            Is (Instruction.Mov Register.Rsi (Source.Mem buffer.word))
            ▹ Read plan local (above Register.Rsi 0))
    }
{
    pass.emit(Mov(Rsi, Mem(buffer.word)));
    pass.read(local, at(Rsi, 0))?;
    Ok(())
}
