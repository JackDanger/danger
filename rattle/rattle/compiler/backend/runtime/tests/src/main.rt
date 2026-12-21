// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Links a program that uses pages, a thread and a futex, and writes it to the path that it is
//! given, if any. That program prints "ok" after 1.25 seconds and exits with 42.

#![targets("x86_64-linux")]
#![total(derives)]
#![dialect(Rust)]

ghost { from Rattle.assembler.specs.Labels use SettlesWithin };

#[cfg(test)]
mod stacks;

use assembler::AluOp::{Add, Cmp};
use assembler::Instruction::{Alu, Mov, Ret, Store};
use assembler::Register::{R14, Rax, Rbx, Rcx, Rdi, Rdx, Rsi};
use assembler::RelativeOp::{Call, Jump, JumpIf, LoadAddress};
use assembler::Source::{Imm, Mem, Reg};
use assembler::{Address, Assembler, Condition, Register, Width};
use base::{ItemId, Name};
use object::{Contents, Data, Declaration, Definition, Object, Pointer, Runtime, Symbol};
use pool::Pool;
use runtime::RuntimeConfig;
use std::fs::OpenOptions;
use std::io::Write;
use std::os::unix::fs::OpenOptionsExt;

#[unconfined]
fn main() {
    let definitions = vec![
        define("main", parent()),
        define("child", child()),
        define("descriptor", pointer_to("child", 0)),
        define(
            "text",
            Contents::Constant(Data::new(b"look\n".to_vec(), Vec::new(), 1))
        ),
        define("message", pointer_to("text", 2)),
        define("local", Contents::ThreadLocal(8, 8)),
    ];
    let objects = vec![
        runtime::object(
            declare("main"),
            &runtime::Calls::all(),
            &runtime::Fills::new(),
            RuntimeConfig::new(4096),
            4096
        ),
        Object::new(definitions, Vec::new()),
    ];
    let file = link::link(&objects, &Pool::new(1)).expect("the program links");

    if let Some(path) = std::env::args().nth(1) {
        let opened = OpenOptions::new()
            .write(true)
            .create_new(true)
            .mode(0o777)
            .open(&path);
        let mut program = opened.expect("the path is free");
        program
            .write_all(file.to_vec().as_slice())
            .expect("there is room");
    }
}

/// Maps a word, has a child fill it, and adds its own thread local to what it finds.
fn parent() -> Contents {
    let mut asm = Assembler::new();
    let sleep = asm.new_label();
    let to_sleep = sleep.label();

    add_to_local(&mut asm, 2);
    asm.emit(Mov(Rdi, Imm(8)));
    call(&mut asm, Runtime::MapPages);
    asm.emit(Mov(Rbx, Reg(Rax)));

    // Nothing can wake this one, so it has to time out.
    wait(&mut asm, true);

    // A descriptor's code is the word below its address.
    asm.refer(LoadAddress(Rdi), symbol("descriptor"));
    asm.emit(Alu(Add, Rdi, Imm(8)));
    asm.emit(Mov(Rsi, Reg(Rbx)));
    asm.emit(Mov(Rdx, Imm(1)));
    call(&mut asm, Runtime::Spawn);

    asm.bind(sleep);
    wait(&mut asm, false);
    asm.emit(Mov(Rax, Mem(at(Rbx))));
    asm.emit(Alu(Cmp, Rax, Imm(0)));
    asm.jump(JumpIf(Condition::Equal), to_sleep);

    // The word survives its page's growth.
    asm.emit(Mov(Rdi, Reg(Rbx)));
    asm.emit(Mov(Rsi, Imm(8)));
    asm.emit(Mov(Rdx, Imm(1 << 26)));
    call(&mut asm, Runtime::RemapPages);

    asm.emit(Mov(Rdi, Reg(Rax)));
    asm.emit(Mov(Rsi, Imm(1 << 26)));
    asm.emit(Mov(Rbx, Mem(at(Rax))));
    call(&mut asm, Runtime::UnmapPages);

    asm.emit(Mov(Rdi, Imm(1)));
    asm.refer(LoadAddress(Rsi), symbol("message"));
    asm.emit(Mov(Rsi, Mem(at(Rsi))));
    asm.emit(Mov(Rdx, Imm(3)));
    call(&mut asm, Runtime::SystemCall(ItemId::root("write")));

    add_to_local(&mut asm, 0);
    asm.emit(Alu(Add, Rax, Reg(Rbx)));
    asm.emit(Ret);
    Contents::Code(asm.finish_short())
}

/// Stores 40 more than its own thread local, which starts as 0, and wakes the parent.
fn child() -> Contents {
    let mut asm = Assembler::new();

    add_to_local(&mut asm, 40);
    asm.emit(Store(Width::Bits64, at(Rdi), Rax));
    asm.emit(Mov(Rsi, Imm(-1)));
    asm.refer(Jump, Symbol::Runtime(Runtime::Wake));
    Contents::Code(asm.finish_short())
}

/// Sleeps while the word at `rbx` is 0, for at most 1.25 seconds if there is a timeout.
fn wait(asm: &mut Assembler, has_timeout: bool)
    ensures settles { SettlesWithin asm.old asm.new 256 }
{
    asm.emit(Mov(Rdi, Reg(Rbx)));
    asm.emit(Mov(Rsi, Imm(0)));
    asm.emit(Mov(Rdx, Imm(has_timeout as i32)));
    asm.emit(Mov(Rcx, Imm(1_250_000_000)));
    call(asm, Runtime::Wait);
}

/// Leaves the new value in `rax`.
fn add_to_local(asm: &mut Assembler, amount: i32)
    ensures settles { SettlesWithin asm.old asm.new 256 }
{
    asm.refer(LoadAddress(Rcx), symbol("local"));
    asm.emit(Alu(Add, Rcx, Reg(R14)));
    asm.emit(Mov(Rax, Mem(at(Rcx))));
    asm.emit(Alu(Add, Rax, Imm(amount)));
    asm.emit(Store(Width::Bits64, at(Rcx), Rax));
}

fn call(asm: &mut Assembler, routine: Runtime)
    ensures settles { SettlesWithin asm.old asm.new 128 }
{
    asm.refer(Call, Symbol::Runtime(routine));
}

fn at(base: Register) -> Address {
    Address { base, offset: 0 }
}

fn pointer_to(name: &str, addend: u64) -> Contents {
    Contents::Constant(Data::new(vec![0; 8], vec![Pointer::new(0, symbol(name), addend)], 8))
}

fn symbol(name: &str) -> Symbol {
    if name == "local" {
        Symbol::ThreadLocal(ItemId::root(name))
    } else {
        Symbol::Static(ItemId::root(name))
    }
}

fn declare(name: &str) -> Declaration {
    Declaration::new(symbol(name), Name::new(name), Vec::new())
}

fn define(name: &str, contents: Contents) -> Definition {
    Definition::new(declare(name), contents)
}
