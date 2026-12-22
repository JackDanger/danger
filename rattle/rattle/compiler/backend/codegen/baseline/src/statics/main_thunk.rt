// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The code that makes the copies' descriptors before `main`.

ghost { from Rattle.assembler.specs.Assembler use Appends, Meets };
ghost { from Rattle.assembler.specs.Labels use Settles };
ghost { use Rattle.x64_refinement.specs.Internal.Startup as spec };
ghost { from RattleLemmas.Results use IfOk };

use crate::refusal::Refusal;
use assembler::Instruction::Alu;
use assembler::Register::{R15, Rdi, Rsi, Rsp};
use assembler::RelativeOp::{Call, Jump, JumpIf, LoadAddress};
use assembler::Source::{Imm, Reg};
use assembler::{AluOp, Assembler, Condition};
use base::ItemId;
use object::{Code, Runtime, Symbol};
use recipes::format::routine;

/// `main`'s thunk, which starts these items and then jumps to `main`.
pub fn startup_thunk(main: ItemId, items: &[ItemId]) -> Result<Code, Refusal>
    ensures { IfOk result λ code. Meets code (spec.StartupCode main items.now) }
{
    let mut asm = Assembler::new();
    start_and_jump(&mut asm, main, items);
    match asm.finish() {
        Ok(code) => Ok(code),
        Err(_) => Err(Refusal::LargeCode),
    }
}

fn start_and_jump(asm: &mut Assembler, main: ItemId, items: &[ItemId])
    ensures appends { Appends asm.old asm.new (spec.StartupCode main items.now) }
    ensures settles { Settles asm.old asm.new }
{
    asm.emit(Alu(AluOp::Sub, Rsp, Imm(8)));
    asm.emit(Alu(AluOp::Cmp, Rsp, Reg(R15)));
    asm.refer(JumpIf(Condition::Less), Symbol::Runtime(Runtime::Overflow));

    start_all(asm, items);

    asm.emit(Alu(AluOp::Add, Rsp, Imm(8)));
    asm.refer(Jump, Symbol::Function(main));
}

fn start_all(asm: &mut Assembler, items: &[ItemId])
    ensures appends { Appends asm.old asm.new (spec.StartAll items.now) }
    ensures settles { Settles asm.old asm.new }
{
    for id in items {
        start(asm, *id);
    }
}

fn start(asm: &mut Assembler, id: ItemId)
    ensures appends { Appends asm.old asm.new (spec.StartItem id) }
    ensures settles { Settles asm.old asm.new }
{
    asm.refer(LoadAddress(Rsi), Symbol::Shortcut(id));
    asm.refer(LoadAddress(Rdi), Symbol::Recipe(id));
    asm.refer(Call, Symbol::Runtime(Runtime::Table(routine::START)));
}
