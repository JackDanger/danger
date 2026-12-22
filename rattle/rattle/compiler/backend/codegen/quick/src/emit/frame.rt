// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The frame, and the ways out of a function.

ghost { from Rattle.flat.specs.Internal.Writing.Effects use CanBeMade };
ghost {
  from Rattle.flat.specs.Internal.Writing.Emitting use
    IsGiven, IsSized, Opens, Operates, SameButCode, if_used, setup_of
};
ghost { from Rattle.flat.specs.Internal.Writing.Forms use alu_of };
ghost { from Rattle.flat.specs.Internal.Writing.Ranges use HasSymbol, ReloadsExist };
ghost { use Rattle.flat.specs.Placed };
ghost { from Rattle.flat.specs.Placed use saved_in };
ghost { from Rattle.flat.specs.View use HasSymbols, program_of };
ghost { from Rattle.flat.specs.Written use Adds };
ghost { from Rattle.flat_ir.specs.Program use op_at };
ghost { from Rattle.flat_ir.types use Kind as Kinds };
ghost { use Rattle.flat_machine.specs.Internal.Selected };
ghost { from Rattle.flat_machine.specs.Lines use pops, pushes };
ghost { use Rattle.flat_machine.specs.Live };
ghost { use Rattle.o3_interface.specs.Names };
ghost { from Rattle.o3_interface.specs.Names use is_trap, to_symbol };
ghost { from std.Bool use ◌||◌ };
ghost { from std.List use map };

use crate::allocate::may_jump;
use crate::builder::Builder;
use crate::emit::moves::{before_call, make_moves};
use crate::emit::{Emitter, symbol};
use crate::encode::{Encoder, control, direct, memory, words};
use flat_ir::*;
use limits::MAX_FRAME_TESTED_LATE;
use object::{Runtime, Symbol};

#[derive(Clone, Copy)]
pub struct Frame {
    /// Below the saved registers.
    pub size: u32,
    /// The stack is tested before each call, and not at the start.
    pub checks_late: bool,
}

pub const NO_FRAME: Frame = Frame {
    size: 0,
    checks_late: false,
};

/// The bytes that the saved registers take.
#[inline(always)]
pub fn pushed(used: u32) -> u32
    ensures { result ≡ 8 * length (saved_in used) }
{
    8 * (has(used, 3) as u32 + has(used, 5) as u32 + has(used, 12) as u32 + has(used, 13) as u32)
}

pub fn prologue<level l>(e: &mut Emitter<'_>)
where
    l >= 1,
    logic l
    requires { IsGiven e.old × HasSymbols e.old.b.now }
    ensures { Opens e.old e.new }
{
    let used = e.a.used;
    save(e.out, used, 3);
    save(e.out, used, 5);
    save(e.out, used, 12);
    save(e.out, used, 13);
    if !is_framed(e) {
        return;
    }

    let above = pushed(used) + 8;
    let size = (e.a.frame_size + above + 15) / 16 * 16 - above;
    let checks_late = may_check_late(e, size);
    e.frame = Frame { size, checks_late };
    make_frame(e.out, e.frame);
}

fn make_frame<level l>(out: &mut Encoder, frame: Frame)
where
    l >= 1,
    logic l
    ensures {
        frame.size < 2 ^ 31
        → Adds out.old out.new (Selected.making_frame frame.checks_late frame.size)
    }
{
    if frame.checks_late {
        return move_rsp(out, SUB, frame.size);
    }
    take_frame(out, frame.size);
}

/// A small frame fits in what is reserved below the limit, so only a callee needs the test.
fn may_check_late(e: &Emitter<'_>, size: u32) -> bool
    requires { HasSymbols e.now.b.now }
    ensures {
        size ≡ Placed.frame_size e.now.b.now e.now.s.now e.now.a.now
        → result ≡ Placed.checks_late e.now.b.now e.now.s.now e.now.a.now
    }
{
    e.a.calls.is_empty() && size <= MAX_FRAME_TESTED_LATE && all_may_wait(e.b)
}

fn all_may_wait(b: &Builder) -> bool
    requires { HasSymbols b.now }
    ensures { result ≡ Placed.all_may_wait (program_of b.now) (length b.now.ops) }
{
    let mut all = true;
    for position in 0..b.ops.len() {
        all &= may_wait(b, position);
    }
    all
}

/// Whether a call here is the run's last, and the process may end at it for want of stack.
#[inline(always)]
fn may_wait(b: &Builder, position: u32) -> bool
    requires { HasSymbols b.now × (position < length b.now.ops) }
    ensures { result ≡ Live.may_wait (program_of b.now) position }
{
    let op = b.ops.item(position);
    if op.kind != Kind::Call {
        return true;
    }
    let is_last = (op.x == FOR_GOOD) | may_jump(b, position);
    if !is_last {
        return false;
    }
    may_end_at(symbol(b, op.c))
}

fn may_end_at(symbol: Symbol) -> bool
    ensures { result ≡ Names.may_overflow (to_symbol symbol) || is_trap (to_symbol symbol) }
{
    matches!(
        symbol,
        Symbol::Function(_) | Symbol::Runtime(Runtime::Panic | Runtime::Overflow)
    )
}

fn take_frame<level l>(out: &mut Encoder, size: u32)
where
    l >= 1,
    logic l
    ensures { size < 2 ^ 31 → Adds out.old out.new (Selected.taking_frame size) }
{
    if size <= MAX_FRAME_TESTED_LATE {
        move_rsp(out, SUB, size);
        return control::check_stack(out, RSP);
    }
    // No parameter comes in `rax`.
    words::lea(out, 8, RAX, memory(RSP, size.wrapping_neg()));
    control::check_stack(out, RAX);
    move_rsp(out, SUB, size);
}

/// A call or a return.
#[inline(always)]
pub fn leave<level l>(e: &mut Emitter<'_>, op: Op, position: u32)
where
    l >= 1,
    logic l
    requires can { HasSymbol e.old.b.now op × CanBeMade e.old.moves.old }
    requires reloads { ReloadsExist e.old.s.now e.old.a.now }
    ensures same { SameButCode e.old e.new }
    ensures operates {
        (op.kind ≡ Kinds.Call) ⊎ (op.kind ≡ Kinds.Return) → Operates e.old e.new position op
    }
{
    before_call(e, op, position);
    make_moves(e.out, e.moves);
    if op.kind == Kind::Call {
        call(e, op);
    } else {
        epilogue(e);
    }
}

fn epilogue<level l>(e: &mut Emitter<'_>)
where
    l >= 1,
    logic l
    ensures same { SameButCode e.old e.new × (e.new.moves.old ≡ e.old.moves.old) }
    ensures closes {
        (given : IsGiven e.old)
        → IsSized e.old
        → Adds e.old.out.old e.new.out.old (Selected.epilogue (setup_of given))
    }
{
    let used = e.a.used;
    move_rsp(e.out, ADD, e.frame.size);
    restore(e.out, used, 13);
    restore(e.out, used, 12);
    restore(e.out, used, 5);
    restore(e.out, used, 3);
    control::ret(e.out);
}

/// The arguments are in place.
#[inline(always)]
fn call<level l>(e: &mut Emitter<'_>, op: Op)
where
    l >= 1,
    logic l
    requires { HasSymbol e.old.b.now op × (op.kind ≡ Kinds.Call) }
    ensures same { SameButCode e.old e.new × (e.new.moves.old ≡ e.old.moves.old) }
    ensures calls {
        (given : IsGiven e.old) (position : ℕ)
        → IsSized e.old
        → (op_at (setup_of given).program position ≡ op) × (op.kind ≡ Kinds.Call)
        → Adds e.old.out.old e.new.out.old (Selected.call_lines (setup_of given) op)
    }
{
    if op.x == BY_POINTER {
        return control::call_pointer(e.out);
    } else if op.x == BY_DESCRIPTOR {
        return control::call_descriptor(e.out);
    }
    let symbol = symbol(e.b, op.c);
    if is_framed(e) {
        return call_from_frame(e.out, e.frame.checks_late, symbol);
    }

    // No run goes on after it. A function with no frame hasn't aligned or checked the stack, so it
    // leaves that as it was.
    move_rsp(e.out, ADD, pushed(e.a.used));
    control::jump_to_symbol(e.out, symbol);
}

#[inline(always)]
fn call_from_frame<level l>(out: &mut Encoder, checks_late: bool, symbol: Symbol)
where
    l >= 1,
    logic l
    ensures { Adds out.old out.new (Selected.calling_from_frame checks_late symbol) }
{
    if !checks_late {
        return control::call_symbol(out, symbol);
    }
    if !may_overflow(symbol) {
        return control::jump_to_symbol(out, symbol);
    }
    control::check_stack(out, RSP);
    control::call_symbol(out, symbol);
}

fn may_overflow(symbol: Symbol) -> bool
    ensures { result ≡ Names.may_overflow (to_symbol symbol) }
{
    matches!(symbol, Symbol::Function(_))
}

#[inline(always)]
fn save<level l>(out: &mut Encoder, used: u32, own: u8)
where
    l >= 1,
    logic l
    ensures { (own < 16) × ¬ (own ≡ 4) → Adds out.old out.new (map pushes (if_used used own)) }
{
    if has(used, own as u32) {
        control::push(out, own);
    }
}

#[inline(always)]
fn restore<level l>(out: &mut Encoder, used: u32, own: u8)
where
    l >= 1,
    logic l
    ensures { (own < 16) × ¬ (own ≡ 4) → Adds out.old out.new (map pops (if_used used own)) }
{
    if has(used, own as u32) {
        control::pop(out, own);
    }
}

fn move_rsp<level l>(out: &mut Encoder, operator: u8, bytes: u32)
where
    l >= 1,
    logic l
    ensures {
        (operator < 8) × (bytes < 2 ^ 31)
        → Adds out.old out.new (Selected.moving_rsp (alu_of operator) bytes)
    }
{
    if bytes > 0 {
        words::immediate(out, operator, 8, direct(RSP), bytes as u64);
    }
}

#[inline(always)]
fn is_framed(e: &Emitter<'_>) -> bool
    ensures { result ≡ Placed.is_framed e.now.b.now e.now.s.now e.now.a.now }
{
    (e.a.frame_size != 0) | (e.a.calls.len() > 0)
}
