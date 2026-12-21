// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Instructions on the stack, and those that name a symbol or leave.

ghost { from Rattle.flat.specs.Internal.Writing.Forms use instruction };
ghost { from Rattle.flat.specs.Written use Adds };
ghost { from Rattle.flat_machine.specs.Internal.Selected use adding_base, entering, register };
ghost { use Rattle.flat_machine.specs.Lines };
ghost { from Rattle.machine.types use Width };
ghost { from Rattle.object.types use symbol-Runtime as Runtimes, symbol-Symbol as Symbols };
ghost { from Rattle.x64.types use AluOp, Cond, Inst, Op-Type as Op, Rm as Operands_Rm_ };

use super::{Encoder, direct, memory};
use flat_ir::{R10, R11, RAX};
use object::{Field, Runtime, Symbol};

/// It holds the stack's limit.
const R15: u8 = 15;

#[inline(always)]
pub fn push<level l>(out: &mut Encoder, own: u8)
where
    l >= 1,
    logic l
    ensures { (own < 16) × ¬ (own ≡ 4) → Adds out.old out.new [ Lines.pushes own ] }
{
    out.with_register(4, 0x50, own);
}

#[inline(always)]
pub fn pop<level l>(out: &mut Encoder, own: u8)
where
    l >= 1,
    logic l
    ensures { (own < 16) × ¬ (own ≡ 4) → Adds out.old out.new [ Lines.pops own ] }
{
    out.with_register(4, 0x58, own);
}

#[inline(always)]
pub fn ret<level l>(out: &mut Encoder)
where
    l >= 1,
    logic l
    ensures { Adds out.old out.new [ Lines.plain Inst.Ret ] }
{
    out.byte(0xC3);
}

#[inline(always)]
pub fn pause<level l>(out: &mut Encoder)
where
    l >= 1,
    logic l
    ensures { Adds out.old out.new [ Lines.plain Inst.Pause ] }
{
    out.byte(0xF3);
    out.byte(0x90);
}

#[inline(always)]
pub fn trap<level l>(out: &mut Encoder)
where
    l >= 1,
    logic l
    ensures { Adds out.old out.new [ Lines.trap ] }
{
    out.byte(0x0F);
    out.byte(0x0B);
}

#[inline(always)]
pub fn call_pointer<level l>(out: &mut Encoder)
where
    l >= 1,
    logic l
    ensures { Adds out.old out.new [ Lines.plain (Inst.CallTo (register 10)) ] }
{
    out.op(4, 0xFF, 2, direct(R10));
}

/// Jumps as far into what follows as `rax` says.
pub fn enter_table<level l>(out: &mut Encoder)
where
    l >= 1,
    logic l
    ensures { Adds out.old out.new entering }
{
    find_table(out);
    add_table(out);
    jump_to_entry(out);
}

fn find_table<level l>(out: &mut Encoder)
where
    l >= 1,
    logic l
    ensures { Adds out.old out.new [ Lines.plain (Inst.LeaRip (register 11) (pos 5)) ] }
{
    out.byte(0x4C);
    out.byte(0x8D);
    out.byte(0x1D);
    out.four(5);
}

fn add_table<level l>(out: &mut Encoder)
where
    l >= 1,
    logic l
    ensures { Adds out.old out.new [ Lines.measured adding_base 3 ] }
{
    out.op(8, 0x03, RAX, direct(R11));
}

fn jump_to_entry<level l>(out: &mut Encoder)
where
    l >= 1,
    logic l
    ensures { Adds out.old out.new [ Lines.measured (Inst.JmpTo (register 0)) 2 ] }
{
    out.op(4, 0xFF, 4, direct(RAX));
}

#[inline(always)]
pub fn call_descriptor<level l>(out: &mut Encoder)
where
    l >= 1,
    logic l
    ensures { Adds out.old out.new [ Lines.calls_through 10 ] }
{
    out.op(4, 0xFF, 2, memory(R10, tables::CODE.cast_unsigned()));
}

#[inline(always)]
pub fn call_symbol<level l>(out: &mut Encoder, symbol: Symbol)
where
    l >= 1,
    logic l
    ensures { Adds out.old out.new [ Lines.call_to symbol ] }
{
    out.byte(0xE8);
    out.refer(Field::Near, symbol);
}

#[inline(always)]
pub fn jump_to_symbol<level l>(out: &mut Encoder, symbol: Symbol)
where
    l >= 1,
    logic l
    ensures { Adds out.old out.new [ Lines.jump_to symbol ] }
{
    out.byte(0xE9);
    out.refer(Field::Near, symbol);
}

/// Aborts if the register is below the stack's limit.
#[inline(always)]
pub fn check_stack<level l>(out: &mut Encoder, own: u8)
where
    l >= 1,
    logic l
    ensures {
        own < 16
        → Adds out.old out.new
            [ instruction
                (Op.AluTo AluOp.Cmp Width.W64 (Operands_Rm_.Reg (register own)) (register 15)),
              Lines.branch_to Cond.L (Symbols.Runtime Runtimes.Overflow) ]
    }
{
    out.op(8, 0x39, R15, direct(own));
    out.byte(0x0F);
    out.byte(0x8C);
    out.refer(Field::Near, Symbol::Runtime(Runtime::Overflow));
}

#[inline(always)]
pub fn address_of<level l>(out: &mut Encoder, to: u8, symbol: Symbol)
where
    l >= 1,
    logic l
    ensures { to < 16 → Adds out.old out.new [ Lines.address_of to symbol ] }
{
    out.byte(0x48 + to / 8 * 4);
    out.byte(0x8D);
    out.byte(to % 8 * 8 + 5);
    out.refer(Field::Address(to), symbol);
}
