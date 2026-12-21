// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The program's arguments and environment, which stay where Linux left them on the first stack.
//! MIR finds them through a static.

ghost { from Rattle.assembler.specs.Assembler use Appends };
ghost { from Rattle.assembler.specs.Labels use SettlesWithin };
ghost { use Rattle.runtime.specs.Inputs as spec };

use crate::{at, pages};
use assembler::AluOp::{Add, Cmp};
use assembler::Instruction::{Alu, Cmov, Lea, Load, Mov, Store};
use assembler::Register::{R8, R9, R10, R11, R12, R13, Rax, Rbx, Rcx, Rdi, Rdx, Rsi};
use assembler::RelativeOp::{Jump, JumpIf, LoadAddress};
use assembler::Source::{Imm, Mem, Reg};
use assembler::{Assembler, Condition, Width};
use base::{ItemId, Name};
use object::{Contents, Declaration, Definition, Runtime, Symbol};

/// Pointers to the first argument, to the first variable and to the end of the strings. Then the same
/// three for the list of their addresses.
pub fn bounds() -> Definition
    ensures { spec.IsInputBounds result }
{
    let symbol = Symbol::Static(ItemId::input_bounds());
    let declaration = Declaration::new(symbol, Name::new("_input_bounds"), Vec::new());
    Definition::new(declaration, Contents::Zeroed(48, 8))
}

/// Fills those in from `rdx`, `rcx`, `r8`, `r9`, `r10` and `rdi`.
pub fn record_bounds(asm: &mut Assembler)
    ensures appends { Appends asm.old asm.new spec.RecordsBounds }
    ensures settles { SettlesWithin asm.old asm.new 256 }
{
    asm.refer(LoadAddress(Rax), Symbol::Static(ItemId::input_bounds()));
    asm.emit(Store(Width::Bits64, at(Rax, 0), Rdx));
    asm.emit(Store(Width::Bits64, at(Rax, 8), Rcx));
    asm.emit(Store(Width::Bits64, at(Rax, 16), R8));
    asm.emit(Store(Width::Bits64, at(Rax, 24), R9));
    asm.emit(Store(Width::Bits64, at(Rax, 32), R10));
    asm.emit(Store(Width::Bits64, at(Rax, 40), Rdi));
}

/// Copies the strings into a new mapping, after a list of their addresses, and leaves the bounds for
/// [`record_bounds`]. That is for a hosted program, since libc may have replaced or removed some, and
/// C may write to them. `rbx` has the first stack pointer, and `r13` has the list of variables that
/// libc gave `main`, which may be null.
pub fn copy_strings(asm: &mut Assembler)
    ensures { SettlesWithin asm.old asm.new 2048 }
{
    asm.emit(Mov(Rsi, Imm(0)));
    asm.emit(Mov(R11, Imm(0)));
    asm.emit(Mov(Rdi, Reg(Rbx)));
    pass_list(asm, false);

    // The null that ends the arguments serves as an empty list.
    asm.emit(Alu(Cmp, R13, Imm(0)));
    asm.emit(Cmov(Condition::Equal, R13, Rdi));
    asm.emit(Lea(Rdi, at(R13, -8)));
    pass_list(asm, false);
    asm.emit(Mov(R12, Reg(R11)));
    asm.emit(Alu(Add, Rsi, Reg(R12)));

    pages::call_mmap(asm, pages::MAP_PRIVATE_ANONYMOUS);
    asm.emit(Alu(Cmp, Rax, Imm(0)));
    asm.refer(JumpIf(Condition::Less), Symbol::Runtime(Runtime::Overflow));

    asm.emit(Mov(R9, Reg(Rax)));
    asm.emit(Mov(R11, Reg(Rax)));
    asm.emit(Alu(Add, Rax, Reg(R12)));
    asm.emit(Mov(Rdx, Reg(Rax)));
    asm.emit(Mov(Rsi, Reg(Rax)));
    asm.emit(Mov(Rdi, Reg(Rbx)));

    pass_list(asm, true);
    asm.emit(Mov(Rcx, Reg(Rsi)));
    asm.emit(Mov(R10, Reg(R11)));

    asm.emit(Lea(Rdi, at(R13, -8)));
    pass_list(asm, true);
    asm.emit(Mov(R8, Reg(Rsi)));
    asm.emit(Mov(Rdi, Reg(R11)));
}

/// Moves `rdi` to the null that ends the list after it. It adds to `r11` the size of the list, and
/// to `rsi` the size of its strings with their zeros. If it `copies`, it stores each byte at `rsi`
/// first, and makes a new list at `r11`, where memory is zero.
fn pass_list(asm: &mut Assembler, copies: bool)
    ensures { SettlesWithin asm.old asm.new 256 }
{
    let done = asm.new_label();
    let to_done = done.label();

    let next_string = asm.label_here();
    asm.emit(Alu(Add, Rdi, Imm(8)));
    asm.emit(Alu(Add, R11, Imm(8)));
    asm.emit(Mov(R8, Mem(at(Rdi, 0))));
    asm.emit(Alu(Cmp, R8, Imm(0)));
    asm.jump(JumpIf(Condition::Equal), to_done);
    if copies {
        asm.emit(Store(Width::Bits64, at(R11, -8), Rsi));
    }

    let next_byte = asm.label_here();
    asm.emit(Load(Rax, Width::Bits8, at(R8, 0)));
    if copies {
        asm.emit(Store(Width::Bits8, at(Rsi, 0), Rax));
    }
    asm.emit(Alu(Add, R8, Imm(1)));
    asm.emit(Alu(Add, Rsi, Imm(1)));
    asm.emit(Alu(Cmp, Rax, Imm(0)));
    asm.jump(JumpIf(Condition::NotEqual), next_byte);
    asm.jump(Jump, next_string);

    asm.bind(done);
}
