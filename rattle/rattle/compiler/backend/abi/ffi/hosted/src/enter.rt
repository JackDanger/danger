// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Calls from foreign code, which may come on any thread and on any stack.
//!
//! Rattle code needs its thread locals in `r14` and its stack's limit in `r15`, and C uses both
//! registers for other things. So each thread has a *record* of them, under a pthread key. A thread
//! that foreign code started gets one at its first call.
//!
//! A call stays on the stack that it came on if the record names that stack. Otherwise we don't know
//! where the stack ends, so the call borrows another.

ghost { from Rattle.assembler.specs.Labels use IsMade, SettlesWithin };

use crate::routines::{
    FRAME_BYTES, GUARD, at, call_libc, close_frame, define, map_region, open_frame, routine,
    unmap_region,
};
use adapters::RED_ZONE_BYTES;
use assembler::AluOp::{Add, And, Cmp, Sub};
use assembler::Instruction::{Alu, CallIndirect, FromXmm, Lea, Mov, Ret, Store, ToXmm, ZeroExtend};
use assembler::Register::{R10, R11, R12, R13, R14, R15, Rax, Rbp, Rbx, Rcx, Rdi, Rdx, Rsi, Rsp};
use assembler::RelativeOp::{Call, Jump, JumpIf, LoadAddress};
use assembler::Source::{Imm, Mem, Reg};
use assembler::{Address, Assembler, Condition, Label, Precision, Register, Width, Xmm};
use base::{ItemId, Name};
use object::{Code, Contents, Declaration, Definition, Marker, Runtime, Symbol, foreign_id};

// The fields of a thread's record.

/// The value of `r14`.
const LOCALS: i32 = 0;

/// Null, or the top of a stack that is in use. The word there has that stack's limit.
const STACK: i32 = 8;

/// Null, or a region that the next call can borrow.
const SPARE: i32 = 16;

/// The size of the mapping that the record begins, or 0 if the record lies on a stack.
const MAPPED: i32 = 24;

/// What `STACK` is when no stack is borrowed. It is null for a thread that foreign code started.
const OWN_STACK: i32 = 32;

/// How many calls have borrowed a stack and not yet returned. A coroutine may suspend one.
const OPEN: i32 = 40;

/// A record on a stack takes this much, with the stack's limit above it.
const PUSHED_BYTES: i32 = 64;

/// A mapped record has a page to itself, and then come the thread locals.
const RECORD_PAGE: i32 = 4096;

/// The key has a pushed record's address plus this, which marks it even once its stack is reused.
const PUSHED: i32 = 1;

/// Above `_enter`'s frame, the red zone and the return address come C's stack arguments.
const STACK_ARGUMENTS: i32 = FRAME_BYTES + RED_ZONE_BYTES + 8;

pub fn definitions(reserve: i32) -> Vec<Definition> {
    vec![
        Definition::new(key(), Contents::Zeroed(8, 8)),
        define(adapters::enter(), enter(reserve)),
        define(routine("_adopt_thread"), adopt_thread()),
        define(routine("_borrowed_size"), borrowed_size(reserve)),
        define(routine("_end_thread"), end_thread()),
    ]
}

/// What drops the locals of a thread that foreign code started.
pub fn drop_locals() -> Declaration {
    routine("_drop_locals")
}

pub fn define_drop_locals(destroy_all: Option<ItemId>) -> Definition {
    let mut asm = Assembler::new();
    match destroy_all {
        Some(id) => asm.refer(Jump, Symbol::Function(id)),
        None => asm.emit(Ret),
    }
    define(drop_locals(), asm.finish_short())
}

/// Lets calls in from now on. This needs a spare word at `rsp`.
pub fn create_key(asm: &mut Assembler)
    ensures settles { SettlesWithin asm.old asm.new 1024 }
{
    clear(asm, at(Rsp, 0));
    asm.emit(Mov(Rdi, Reg(Rsp)));
    asm.refer(LoadAddress(Rsi), routine("_end_thread").symbol());
    call_or_overflow(asm, "pthread_key_create");

    asm.emit(Mov(Rax, Mem(at(Rsp, 0))));
    asm.emit(Alu(Add, Rax, Imm(1)));
    asm.refer(LoadAddress(Rdi), key().symbol());
    store(asm, at(Rdi, 0), Rax);
}

/// Gives a thread that we started its record, at the new `rsp`. `r14` and `r15` are set up already.
pub fn push_record(asm: &mut Assembler)
    ensures settles { SettlesWithin asm.old asm.new 2048 }
{
    asm.emit(Lea(Rax, at(Rsp, -8)));
    asm.emit(Alu(Sub, Rsp, Imm(PUSHED_BYTES)));
    store(asm, at(Rax, 0), R15);

    store(asm, at(Rsp, LOCALS), R14);
    store(asm, at(Rsp, STACK), Rax);
    store(asm, at(Rsp, OWN_STACK), Rax);
    clear(asm, at(Rsp, SPARE));
    clear(asm, at(Rsp, MAPPED));
    clear(asm, at(Rsp, OPEN));

    asm.emit(Lea(Rsi, at(Rsp, PUSHED)));
    set_record(asm);
}

/// Undoes that. A later call, as from one of C's destructors, gets new thread locals.
///
/// This leaves the number of open calls in `r12`. Those still use the record and the old locals, so
/// unless it is 0 their memory has to stay.
pub fn pop_record(asm: &mut Assembler)
    ensures settles { SettlesWithin asm.old asm.new 8192 }
{
    let kept = asm.new_label();

    asm.emit(Mov(R12, Reg(Rsp)));
    forget_record(asm);
    jump_if_open(asm, kept.label());
    free_record(asm);

    asm.bind(kept);
    asm.emit(Mov(R12, Mem(at(R12, OPEN))));
    asm.emit(Alu(Add, Rsp, Imm(PUSHED_BYTES)));
}

fn forget_record(asm: &mut Assembler)
    ensures settles { SettlesWithin asm.old asm.new 2048 }
{
    asm.emit(Mov(Rsi, Imm(0)));
    set_record(asm);
}

/// Jumps if the record at `r12` has an open call.
fn jump_if_open(asm: &mut Assembler, kept: Label)
    requires { IsMade asm.old kept }
    ensures settles { SettlesWithin asm.old asm.new 128 }
{
    asm.emit(Mov(Rcx, Mem(at(R12, OPEN))));
    asm.emit(Alu(Cmp, Rcx, Imm(0)));
    asm.jump(JumpIf(Condition::NotEqual), kept);
}

/// Adds to the open calls of the record at `r12`. This changes only `rcx`.
fn count_open(asm: &mut Assembler, change: i32)
    ensures settles { SettlesWithin asm.old asm.new 64 }
{
    asm.emit(Mov(Rcx, Mem(at(R12, OPEN))));
    asm.emit(Alu(Add, Rcx, Imm(change)));
    store(asm, at(R12, OPEN), Rcx);
}

/// Frees the record at `r12` and what it has.
fn free_record(asm: &mut Assembler)
    ensures settles { SettlesWithin asm.old asm.new 4096 }
{
    asm.emit(Mov(Rbx, Mem(at(R12, SPARE))));
    free_spare(asm);

    asm.emit(Mov(Rdi, Reg(R12)));
    asm.emit(Mov(Rsi, Mem(at(R12, MAPPED))));
    asm.refer(Call, Symbol::Runtime(Runtime::UnmapPages));
}

/// Calls `r11` with `r10` at C's stack arguments. The others are in the red zone already.
fn enter(reserve: i32) -> Code {
    let mut asm = Assembler::new();
    let elsewhere = asm.new_label();

    asm.emit(Alu(Sub, Rsp, Imm(RED_ZONE_BYTES)));
    open_frame(&mut asm);
    store(&mut asm, at(Rsp, 0), R11);
    find_record(&mut asm);
    asm.emit(Mov(R14, Mem(at(R12, LOCALS))));

    find_limit(&mut asm, reserve, elsewhere.label());
    asm.emit(Mov(R10, Reg(Rsp)));
    call_saved(&mut asm);

    let done = asm.label_here();
    close_frame(&mut asm);
    asm.emit(Alu(Add, Rsp, Imm(RED_ZONE_BYTES)));
    asm.emit(Ret);

    asm.bind(elsewhere);
    borrow_stack(&mut asm, reserve);
    call_saved(&mut asm);
    return_stack(&mut asm);
    asm.jump(Jump, done);
    asm.finish_short()
}

/// Calls the function in the spare word of the frame at `r10`.
fn call_saved(asm: &mut Assembler)
    ensures settles { SettlesWithin asm.old asm.new 512 }
{
    asm.emit(Mov(R11, Mem(at(R10, 0))));
    asm.emit(Alu(Add, R10, Imm(STACK_ARGUMENTS)));
    asm.emit(CallIndirect(R11));
}

/// Leaves this thread's record in `r12`.
fn find_record(asm: &mut Assembler)
    ensures settles { SettlesWithin asm.old asm.new 1024 }
{
    let found = asm.new_label();

    load_key(asm);
    call_libc(asm, "pthread_getspecific");
    asm.emit(Alu(Cmp, Rax, Imm(0)));
    asm.jump(JumpIf(Condition::NotEqual), found.label());
    asm.refer(Call, routine("_adopt_thread").symbol());

    asm.bind(found);
    asm.emit(Mov(R12, Reg(Rax)));
    asm.emit(Alu(And, R12, Imm(!PUSHED)));
}

/// Sets `r15` if we are on the record's stack, and otherwise jumps. The reserve and the guard count
/// as part of it, so that endless recursion overflows instead of borrowing stack after stack.
fn find_limit(asm: &mut Assembler, reserve: i32, elsewhere: Label)
    requires { IsMade asm.old elsewhere }
    ensures settles { SettlesWithin asm.old asm.new 128 }
{
    asm.emit(Mov(Rax, Mem(at(R12, STACK))));
    asm.emit(Alu(Cmp, Rsp, Reg(Rax)));
    asm.jump(JumpIf(Condition::AboveOrEqual), elsewhere);

    asm.emit(Mov(R15, Mem(at(Rax, 0))));
    asm.emit(Lea(Rax, at(Rsp, reserve)));
    asm.emit(Alu(Add, Rax, Imm(GUARD)));
    asm.emit(Alu(Cmp, Rax, Reg(R15)));
    asm.jump(JumpIf(Condition::Below), elsewhere);
}

/// Moves to the spare region or a new one, and leaves the old `rsp` in `r10`.
fn borrow_stack(asm: &mut Assembler, reserve: i32)
    ensures settles { SettlesWithin asm.old asm.new 2048 }
{
    let mapped = asm.new_label();
    let failed = asm.new_label();

    load_borrowed_size(asm);
    asm.emit(Mov(Rbx, Mem(at(R12, SPARE))));
    clear(asm, at(R12, SPARE));
    asm.emit(Alu(Cmp, Rbx, Imm(0)));
    asm.jump(JumpIf(Condition::NotEqual), mapped.label());
    map_region(asm, failed.label());
    asm.jump(Jump, mapped.label());

    asm.bind(failed);
    asm.refer(Jump, Symbol::Runtime(Runtime::Overflow));

    asm.bind(mapped);
    asm.emit(Lea(R15, at(Rbx, reserve)));
    asm.emit(Mov(R10, Reg(Rsp)));
    asm.emit(Alu(Add, R13, Reg(Rbx)));
    asm.emit(Lea(Rsp, at(R13, -32)));
    store(asm, at(Rsp, 0), R15);
    store(asm, at(Rsp, 8), R10);
    store(asm, at(Rsp, 16), R12);
    store(asm, at(Rsp, 24), Rbx);
    store(asm, at(R12, STACK), Rsp);
    count_open(asm, 1);
}

/// Goes back to C's stack, and keeps the result's registers. The borrowed region becomes the spare.
///
/// The record then names the thread's own stack. If C switches between coroutines, calls may return in
/// any order, so the one that it named before may be gone.
fn return_stack(asm: &mut Assembler)
    ensures settles { SettlesWithin asm.old asm.new 2048 }
{
    asm.emit(Mov(R12, Mem(at(Rsp, 16))));
    asm.emit(Mov(Rsi, Mem(at(Rsp, 24))));
    count_open(asm, -1);
    asm.emit(Mov(Rcx, Mem(at(R12, OWN_STACK))));
    store(asm, at(R12, STACK), Rcx);
    asm.emit(Mov(Rsp, Mem(at(Rsp, 8))));

    asm.emit(Mov(Rbx, Mem(at(R12, SPARE))));
    store(asm, at(R12, SPARE), Rsi);

    // A result has a word at most in each of these, and the frame has the registers that keep them.
    asm.emit(Mov(R12, Reg(Rax)));
    asm.emit(Mov(R14, Reg(Rdx)));
    asm.emit(FromXmm(Precision::Double, R15, Xmm::Xmm0));
    asm.emit(FromXmm(Precision::Double, Rbp, Xmm::Xmm1));
    free_spare(asm);
    asm.emit(Mov(Rax, Reg(R12)));
    asm.emit(Mov(Rdx, Reg(R14)));
    asm.emit(ToXmm(Xmm::Xmm0, R15));
    asm.emit(ToXmm(Xmm::Xmm1, Rbp));
}

/// Frees the region in `rbx`, unless that is null.
fn free_spare(asm: &mut Assembler)
    ensures settles { SettlesWithin asm.old asm.new 1024 }
{
    let done = asm.new_label();

    asm.emit(Alu(Cmp, Rbx, Imm(0)));
    asm.jump(JumpIf(Condition::Equal), done.label());
    load_borrowed_size(asm);
    unmap_region(asm);
    asm.bind(done);
}

fn load_borrowed_size(asm: &mut Assembler)
    ensures settles { SettlesWithin asm.old asm.new 256 }
{
    asm.refer(Call, routine("_borrowed_size").symbol());
}

/// Leaves in `r13` the size of a region with the default stack. It keeps `rdx` and the float registers.
fn borrowed_size(reserve: i32) -> Code {
    let mut asm = Assembler::new();
    runtime::load_stack_size(&mut asm, Rsi);
    runtime::find_region_size(&mut asm, reserve);
    asm.emit(Mov(R13, Reg(Rsi)));
    asm.emit(Ret);
    asm.finish_short()
}

/// Gives a thread that foreign code started its record and its thread locals, and returns the record.
fn adopt_thread() -> Code {
    let mut asm = Assembler::new();

    open_frame(&mut asm);
    asm.refer(LoadAddress(R14), Symbol::Marker(Marker::LocalsStart));
    asm.refer(LoadAddress(R13), Symbol::Marker(Marker::LocalsEnd));
    asm.emit(Alu(Sub, R13, Reg(R14)));
    asm.emit(Alu(Add, R13, Imm(RECORD_PAGE)));

    asm.emit(Mov(Rdi, Reg(R13)));
    asm.refer(Call, Symbol::Runtime(Runtime::MapPages));
    asm.emit(Alu(Cmp, Rax, Imm(0)));
    overflow_if(&mut asm, Condition::Equal);
    asm.emit(Mov(R12, Reg(Rax)));

    asm.emit(Lea(Rsi, at(R12, RECORD_PAGE)));
    runtime::find_thread_pointer(&mut asm);
    store(&mut asm, at(R12, LOCALS), R14);
    store(&mut asm, at(R12, MAPPED), R13);

    asm.emit(Mov(Rsi, Reg(R12)));
    set_record(&mut asm);
    asm.emit(Mov(Rax, Reg(R12)));
    close_frame(&mut asm);
    asm.emit(Ret);
    asm.finish_short()
}

/// libc calls this with the record of a thread that ends. It has cleared the key, which the thread
/// locals' destructors still need.
///
/// If a call is open, the key stays set. libc then calls this again after its other destructors, a
/// few times at most, and one of those may finish the call. Otherwise the record leaks.
fn end_thread() -> Code {
    let mut asm = Assembler::new();

    return_if_pushed(&mut asm);
    open_frame(&mut asm);
    asm.emit(Mov(R12, Reg(Rdi)));
    asm.emit(Mov(Rsi, Reg(R12)));
    set_record(&mut asm);

    let kept = asm.new_label();
    jump_if_open(&mut asm, kept.label());
    asm.refer(Call, drop_locals().symbol());
    jump_if_open(&mut asm, kept.label());

    forget_record(&mut asm);
    free_record(&mut asm);

    asm.bind(kept);
    close_frame(&mut asm);
    asm.emit(Ret);
    asm.finish_short()
}

/// If `rdi` marks a pushed record, foreign code ended a thread that we started. The record may be
/// overwritten by now, so what it has leaks.
fn return_if_pushed(asm: &mut Assembler)
    ensures settles { SettlesWithin asm.old asm.new 128 }
{
    let mapped = asm.new_label();

    asm.emit(Mov(Rax, Reg(Rdi)));
    asm.emit(Alu(And, Rax, Imm(PUSHED)));
    asm.jump(JumpIf(Condition::Equal), mapped.label());
    asm.emit(Ret);
    asm.bind(mapped);
}

/// One more than the pthread key, or 0 until Rattle has started.
fn key() -> Declaration {
    let symbol = Symbol::Static(foreign_id("main").child("key"));
    Declaration::new(symbol, Name::new("_thread_key"), Vec::new())
}

/// Leaves the key in `rdi`, and panics if Rattle hasn't started.
fn load_key(asm: &mut Assembler)
    ensures settles { SettlesWithin asm.old asm.new 256 }
{
    asm.refer(LoadAddress(Rdi), key().symbol());
    asm.emit(Mov(Rdi, Mem(at(Rdi, 0))));
    asm.emit(Alu(Sub, Rdi, Imm(1)));
    asm.refer(JumpIf(Condition::Below), Symbol::Runtime(Runtime::Panic));
}

/// Makes `rsi` the key's value for this thread.
fn set_record(asm: &mut Assembler)
    ensures settles { SettlesWithin asm.old asm.new 1024 }
{
    load_key(asm);
    call_or_overflow(asm, "pthread_setspecific");
}

/// These functions fail only if libc has no more memory or keys.
fn call_or_overflow(asm: &mut Assembler, name: &str)
    ensures settles { SettlesWithin asm.old asm.new 512 }
{
    call_libc(asm, name);
    asm.emit(ZeroExtend(Rax, Width::Bits32));
    asm.emit(Alu(Cmp, Rax, Imm(0)));
    overflow_if(asm, Condition::NotEqual);
}

fn overflow_if(asm: &mut Assembler, condition: Condition)
    ensures settles { SettlesWithin asm.old asm.new 128 }
{
    asm.refer(JumpIf(condition), Symbol::Runtime(Runtime::Overflow));
}

fn clear(asm: &mut Assembler, word: Address)
    ensures settles { SettlesWithin asm.old asm.new 32 }
{
    asm.emit(Mov(Rcx, Imm(0)));
    store(asm, word, Rcx);
}

fn store(asm: &mut Assembler, word: Address, value: Register)
    ensures settles { SettlesWithin asm.old asm.new 16 }
{
    asm.emit(Store(Width::Bits64, word, value));
}
