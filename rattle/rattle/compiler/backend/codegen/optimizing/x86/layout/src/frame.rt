// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Where a function's words lie on the stack, and the code that makes and unmakes the frame.

ghost { from Rattle.wide_low.specs.Grown use Sized };
ghost { from Rattle.x64.types use Mem-Type as Mem };
ghost { from Rattle.x64_layout.specs.View use AlignedFor, FitOf, LongsAt };
ghost { from Rattle.x64_layout_theory.specs.Laid use rsp_reg };
ghost {
  from Rattle.x64_layout_theory.specs.Running use
    Cleared, Entered, Hands, NoCalls, Room, RspLowered, RspMoved, Unmakes
};
ghost { from RattleLemmas.Tests use Passes as T };

use crate::emit;
use crate::emit::push_op;
use block_order::graph;
use ids::FnId;
use machine::{Reg, Size, Vreg, Width};
use support::run;
use wide_low::INSTS;
use wide_x64_low::{FIRST_VIRTUAL, Func, Inst};
use x64::{AluOp, Imm, Long, Mem, Op, RAX, RSP, Rm};
use x64_asm::{Code, Item};

/// Distances from `rsp` as it is in the body.
#[derive(Clone, Copy)]
pub struct Frame {
    pub vectors: u32,
    /// The bytes of a vector register that the function uses.
    pub span: u32,
    pub cells: u32,
    /// Where the return address is, or in a lowered frame where `rsp` as it came is kept.
    pub top: u32,
    /// The function lowers `rsp` to a multiple of 64 first, and `top` holds `rsp` as it came.
    pub lowered: bool,
}

#[derive(Drop)]
pub enum Fitted {
    Frame { frame: Frame },
    TooLarge,
}

/// Every distance from `rsp` fits 31 bits, with the 64 bytes that lowering may add.
const MAX_FRAME: u64 = i32::MAX as u64 - 64;

fn calls(f: &Func) -> bool
    requires { Sized f.now }
    ensures { ¬ (T result) → NoCalls f.now }
{
    for i in 0..f.ninsts {
        if let Inst::Call { .. } = f.insts[i] {
            return true;
        }
    }
    false
}

fn span_of(f: &Func) -> u32
    requires { Sized f.now }
    ensures { ((result ≡ 16) ⊎ (result ≡ 32)) × LongsAt f.now result }
{
    let mut span = 16;
    for i in 0..f.ninsts {
        if let Inst::Op { op } = f.insts[i] {
            match op {
                Op::Long { .. } => span = 32,
                _ => {}
            }
        }
    }
    span
}

fn is_in_frame(mem: Mem) -> bool {
    match mem {
        Mem::Base { base, .. } | Mem::Indexed { base, .. } => base.n == RSP.n,
        Mem::Scaled { .. } => false,
    }
}

/// The heat of a block that is in no loop.
const OUTSIDE_LOOPS: u8 = 1;

fn is_wide_in_frame(inst: Inst) -> bool {
    match inst {
        Inst::Op {
            op: Op::Long {
                op: Long::Load { src: mem, .. } | Long::Store { dst: mem, .. },
            },
        } => is_in_frame(mem),
        _ => false,
    }
}

/// Whether a line in a loop loads or stores 32 bytes at a distance from `rsp`.
fn moves_wide_in_frame(f: &Func) -> bool
    requires { Sized f.now }
{
    for b in 0..f.nblocks {
        let rows = f.blocks[b].insts;
        if graph::heat(f.blocks[b].depth) > OUTSIDE_LOOPS && run::within(rows, INSTS) {
            for k in 0..rows.len {
                if is_wide_in_frame(f.insts[(rows.first + k) as usize]) {
                    return true;
                }
            }
        }
    }
    false
}

/// The function has something wide in its frame, and lowering `rsp` leaves it a multiple of 16 at a
/// call. A function with incoming words on the stack reads them from `rsp`, so it stays where it is.
fn lowers(f: &Func, span: u32, incoming: u32) -> bool
    requires { Sized f.now }
    ensures { result ≡ true → (incoming ≡ 0) × ((8 * f.now.outgoing) % 16 ≡ 0) }
{
    span > 16
        && incoming == 0
        && f.outgoing % 2 == 0
        && (f.nxmms > FIRST_VIRTUAL || moves_wide_in_frame(f))
}

/// `top`, or 8 more where `rsp` would not be a multiple of 16 in the body and a callee, the area
/// or the vector cells rely on it.
fn aligned_top(f: &Func, top: u64) -> u64
    requires { Sized f.now × (top % 8 ≡ 0) × (top < 2 ^ 63) }
    ensures {
        (top ≤ result)
        × (result ≤ top + 8)
        × AlignedFor f.now result
        × (32 < f.now.nxmms → (result + 8) % 16 ≡ 0)
    }
{
    if top % 16 != 0 {
        return top;
    }
    if f.area == 0 && f.nxmms <= FIRST_VIRTUAL && !calls(f) {
        return top;
    }
    top + 8
}

/// Where the vector cells start: in a lowered frame at a line of the cache, and else, if there are
/// any, at a multiple of 16, so that no cell of 16 bytes lies over two lines or two pages.
fn vectors_at(f: &Func, below: u64, lowered: bool) -> u64
    requires { (below < 2 ^ 40) × (lowered ≡ true → below % 16 ≡ 0) }
    ensures {
        (below + f.now.area ≤ result)
        × (result ≤ below + f.now.area + 63)
        × (32 < f.now.nxmms → result % 16 ≡ 0)
    }
{
    if lowered {
        below + (f.area as u64 + 63) / 64 * 64
    } else if f.nxmms > FIRST_VIRTUAL {
        (below + f.area as u64 + 15) / 16 * 16
    } else {
        below + f.area as u64
    }
}

/// In a lowered frame the area and the vector cells start at multiples of 64, so the frame above
/// the outgoing words is whole lines of the cache.
pub fn fit(f: &Func, incoming: u32) -> Fitted
    requires { Sized f.now × (32 ≤ f.now.nregs) × (32 ≤ f.now.nxmms) }
    ensures { FitOf f.now incoming result }
{
    let span = span_of(f);
    let below = 8 * f.outgoing as u64;
    let lowered = lowers(f, span, incoming);
    let vectors = vectors_at(f, below, lowered);
    let cells = (vectors + span as u64 * (f.nxmms - FIRST_VIRTUAL) as u64 + 7) / 8 * 8;
    let mut top = aligned_top(f, cells + 8 * (f.nregs - FIRST_VIRTUAL) as u64);
    if lowered {
        top = (top + 8 - below + 63) / 64 * 64 + below - 8;
    }
    if top + 8 + 8 * incoming as u64 > MAX_FRAME {
        return Fitted::TooLarge;
    }
    Fitted::Frame {
        frame: Frame {
            vectors: vectors as u32,
            span,
            cells: cells as u32,
            top: top as u32,
            lowered,
        },
    }
}

fn at(disp: u32) -> Mem
    requires { disp < 2 ^ 31 }
    ensures { result ≡ Mem.Base rsp_reg (pos disp) }
{
    Mem::Base {
        base: RSP,
        disp: disp as i32,
    }
}

impl Frame {
    pub fn cell(self, reg: Reg) -> Mem
        requires { (32 ≤ reg.n) × (self.cells + 8 * (reg.n - 32) < 2 ^ 31) }
        ensures { result ≡ Mem.Base rsp_reg (pos (self.cells + 8 * (reg.n - 32))) }
    {
        at(self.cells + 8 * (reg.n - FIRST_VIRTUAL))
    }

    pub fn xmm_cell(self, xmm: Vreg) -> Mem
        requires { (32 ≤ xmm.n) × (self.vectors + self.span * (xmm.n - 32) < 2 ^ 31) }
        ensures { result ≡ Mem.Base rsp_reg (pos (self.vectors + self.span * (xmm.n - 32))) }
    {
        at(self.vectors + self.span * (xmm.n - FIRST_VIRTUAL))
    }

    pub fn incoming(self, nth: u32) -> Mem
        requires { self.top + 8 + 8 * nth < 2 ^ 31 }
        ensures { result ≡ Mem.Base rsp_reg (pos (self.top + 8 + 8 * nth)) }
    {
        at(self.top + 8 + 8 * nth)
    }

    /// How far below `rsp` as it came a call from the body finds `rsp`: lowering takes up to 56
    /// bytes, as `rsp` comes 8 past a multiple of 16, and the word that keeps `rsp` 8 more.
    pub fn extent(self) -> u32
        requires { self.top < 2 ^ 31 }
        ensures { result ≡ self.top + 8 + cond self.lowered 64 0 }
    {
        if self.lowered {
            self.top + 72
        } else {
            self.top + 8
        }
    }

    /// Nothing touches the frame's pages in order, since the frame is compared with the stack's limit.
    pub fn enter(self, out: &mut Code)
        requires { Room out.old × (out.old.nitems ≡ 0) × (self.top < 2 ^ 31) }
        ensures { Entered out.old out.new self.lowered self.top × Room out.new }
    {
        if self.lowered {
            lower(out);
        }
        move_rsp(out, AluOp::Sub, self.top);
    }

    /// Clears the upper halves before a call or return: code without VEX runs slowly while they hold
    /// anything.
    pub fn clear_upper(self, out: &mut Code)
        requires { Room out.old }
        ensures { Cleared out.old out.new × Room out.new }
    {
        if self.span > 16 {
            emit::push_inst(out, x64::Inst::Vzeroupper);
        }
    }

    pub fn leave(self, out: &mut Code)
        requires { Room out.old × (self.top < 2 ^ 31) }
        ensures { Unmakes out.old out.new self.lowered self.top × Room out.new }
    {
        self.clear_upper(out);
        if self.lowered {
            let op = Op::Mov {
                s: Size::S64,
                dst: RSP,
                src: Rm::Mem { mem: at(self.top) },
            };
            push_op(out, op);
        } else {
            move_rsp(out, AluOp::Add, self.top);
        }
        emit::push_inst(out, x64::Inst::Ret);
    }

    /// Leaves by a jump to `callee`, which finds the stack as this function found it.
    pub fn leave_for(self, callee: FnId, out: &mut Code)
        requires { Room out.old × (self.top < 2 ^ 31) }
        ensures { Hands out.old out.new self.top callee × Room out.new }
    {
        self.clear_upper(out);
        move_rsp(out, AluOp::Add, self.top);
        emit::push(out, Item::Tail { callee });
    }
}

pub fn outgoing(nth: u32) -> Mem
    requires { 8 * nth < 2 ^ 31 }
    ensures { result ≡ Mem.Base rsp_reg (pos (8 * nth)) }
{
    at(8 * nth)
}

fn move_rsp(out: &mut Code, op: AluOp, by: u32)
    requires { Room out.old × (by < 2 ^ 31) }
    ensures { RspMoved out.old out.new op by × Room out.new }
{
    if by > 0 {
        let dst = Rm::Reg { reg: RSP };
        let imm = Imm::I64 { value: by as i32 };
        push_op(out, Op::AluImm { op, dst, imm });
    }
}

/// Lowers `rsp` to a multiple of 64, and leaves what it was where `rsp` then points, as a call leaves
/// a return address.
fn lower(out: &mut Code)
    requires { Room out.old }
    ensures { RspLowered out.old out.new × Room out.new }
{
    let op = Op::Mov {
        s: Size::S64,
        dst: RAX,
        src: Rm::Reg { reg: RSP },
    };
    push_op(out, op);
    let op = Op::AluImm {
        op: AluOp::And,
        dst: Rm::Reg { reg: RSP },
        imm: Imm::I64 { value: -64 },
    };
    push_op(out, op);
    move_rsp(out, AluOp::Sub, 8);
    let op = Op::Store {
        w: Width::W64,
        dst: at(0),
        src: RAX,
    };
    push_op(out, op);
}
