// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A choice between two sums with one term in common is that term plus a choice. A sum that a loop
//! carries then waits for one addition in each turn, and a count takes the flag of its test. The
//! same holds of `^` and `|`.

ghost { from Rattle.mid.types use Inst };
ghost { from Rattle.shallow.specs.Levels use Descends };
ghost { from Rattle.simplify.specs.Rules.Sums use AddedTo, Gathers, SharedBy, reading };
ghost { from Rattle.simplify.specs.Walk.Conditions use LiveTest, Selecting };
ghost { from Rattle.simplify.specs.Walk.Told use Live, Valued, WalkOk, inst_word, out_of };
ghost { from Rattle.simplify.specs.Walk.Values use InTable };
ghost { from Rattle.simplify.types use walk-state-Dest as Dest };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::link::Link;
use crate::ssa::roles::{Role, Roles};
use crate::walk::arith;
use crate::walk::arith::selects;
use crate::walk::deciding::picked::pick;
use crate::walk::state::{Dest, Stage, Walk};
use crate::walk::tables::values::{Values, class, def};
use ids::{Class, Label};
use machine::{Size, Width};
use mid::{Addr, BLOCKS, Base, BinOp, Cond, Func, INSTS, Index, Inst, Operand, REGS, Reg, Test};
use mid_func::operand::{imm, is_imm, reg, same, same_pair};
use shallow::{Descent, FixedStack, Nested};
use stack::Step;
use support::word;

/// The choice is between `op` of `from` and `yes`, and of `from` and `no`.
#[derive(Clone, Copy)]
pub struct Shared {
    pub op: BinOp,
    pub s: Size,
    pub from: Operand,
    pub yes: Operand,
    pub no: Operand,
}

const NOTHING: Operand = Operand::Imm { bits: 0 };

/// The instruction that wrote the operand. Unlike `def`, it asks nothing of the operand and
/// promises nothing, which is enough for a search.
fn writer(out: &Func, v: &Values, a: Operand) -> Inst {
    if let Operand::Reg { reg } = a {
        if let Link::Row { row } = v.writer[reg.id as usize % REGS] {
            return out.insts[row as usize % INSTS];
        }
    }
    Inst::Nop
}

fn sides(test: Test) -> (Operand, Operand) {
    match test {
        Test::Int { lhs, rhs, .. } => (lhs, rhs),
        Test::Float { lhs, rhs, .. } => (reg(lhs), reg(rhs)),
    }
}

fn parts(addr: Addr) -> (Operand, Operand) {
    let base = match addr.base {
        Base::Reg { reg: r } => reg(r),
        Base::Area => NOTHING,
    };
    match addr.index {
        Index::Scaled { reg: r, .. } => (base, reg(r)),
        Index::None => (base, NOTHING),
    }
}

/// What an instruction on words waits for.
fn inputs(inst: Inst) -> [Operand; 4] {
    match inst {
        Inst::Bin { lhs, rhs, .. } => [lhs, rhs, NOTHING, NOTHING],
        Inst::Un { src, .. }
        | Inst::Zext { src, .. }
        | Inst::Sext { src, .. }
        | Inst::AssumeFits { src, .. } => [reg(src), NOTHING, NOTHING, NOTHING],
        Inst::Set { test, .. } => {
            let (lhs, rhs) = sides(test);
            [lhs, rhs, NOTHING, NOTHING]
        }
        Inst::Select { test, yes, no, .. } => {
            let (lhs, rhs) = sides(test);
            [lhs, rhs, yes, no]
        }
        Inst::Load { addr, .. } | Inst::Lea { addr, .. } => {
            let (base, index) = parts(addr);
            [base, index, NOTHING, NOTHING]
        }
        _ => [NOTHING; 4],
    }
}

/// How many instructions are looked through for what a value waits for.
const MAX_DEPTH: u32 = 5;

const FRAMES: usize = MAX_DEPTH as usize;

/// The operands from `next` on, and how many instructions to look through.
#[derive(Clone, Copy)]
struct Read {
    operands: [Operand; 4],
    next: usize,
    depth: u32,
}

/// The search for an operand that is computed from `x`.
#[derive(Clone, Copy)]
struct Follows<'a> {
    out: &'a Func,
    v: &'a Values,
    x: Operand,
}

impl Follows<'_> {
    fn look(&self, read: Read) -> Step<Read, Read, bool>
        ensures { Descends reading read.depth (reading.calls read) result }
    {
        for k in read.next..4 {
            let a = read.operands[k];
            if same(a, self.x) {
                return Step::Done(true);
            }
            if read.depth > 0 && !is_imm(a) {
                let below = Read {
                    operands: inputs(writer(self.out, self.v, a)),
                    next: 0,
                    depth: read.depth - 1,
                };
                return Step::Call(
                    below,
                    Read {
                        next: k + 1,
                        ..read
                    },
                );
            }
        }
        Step::Done(false)
    }
}

impl Nested<Read> for Follows<'_> {
    type Frame = Read;

    type Value = bool;

    ghost levels = { reading };

    fn start(&mut self, task: Read) -> Step<Read, Read, bool> {
        self.look(task)
    }

    fn resume(&mut self, frame: Read, value: bool) -> Step<Read, Read, bool> {
        if value {
            return Step::Done(true);
        }
        self.look(frame)
    }
}

/// Whether one of the operands is computed from `x`.
fn any_follows(out: &Func, v: &Values, operands: [Operand; 4], x: Operand) -> bool {
    let read = Read {
        operands,
        next: 0,
        depth: MAX_DEPTH,
    };
    shallow::run(
        &mut Follows { out, v, x },
        read,
        FixedStack::<_, FRAMES>::new(),
    )
}

fn block_of(roles: &Roles, phi: Reg) -> Option<Label> {
    match roles.of[phi.id as usize % REGS] {
        Role::Phi { block, .. } => Some(block),
        Role::Value => None,
    }
}

/// Whether the register is a phi at the head of a loop round this block.
pub fn is_round(w: &Walk, phi: Reg) -> bool
    requires { WalkOk w.now }
{
    let Some(block) = block_of(w.roles, phi) else {
        return false;
    };
    let loops = &w.analyses.loops;
    loops.is_head[block.id as usize % BLOCKS] && loops.contains(&w.analyses.graph, block, w.block)
}

/// How many operations may stand between a loop's phi and the choice.
const MAX_SUMS: u32 = 3;

const ROOM: usize = MAX_SUMS as usize + 1;

/// The value at the head of a loop round this block to which sums added to give `x`. With `mixes`,
/// any operation on two words counts.
fn carried(w: &Walk, x: Operand, mixes: bool) -> Option<Operand>
    requires { WalkOk w.now }
{
    let mut terms = Descent::<_, ROOM>::new(x, MAX_SUMS);
    while let Some((term, depth)) = terms.next() {
        match writer(w.out, &w.t.values, term) {
            Inst::Move {
                src: Operand::Reg { reg: phi },
                ..
            } if is_round(w, phi) => return Some(term),
            Inst::Bin { op, lhs, rhs, .. } if depth > 0 && (mixes || op == BinOp::Add) => {
                terms.enter_both(lhs, rhs)
            }
            _ => {}
        }
    }
    None
}

/// Whether the term is 0 where a value is 0 and else that value, which needs no choice.
fn is_plain(test: Test, x: Shared) -> bool {
    let Test::Int {
        cond,
        lhs,
        rhs: Operand::Imm { bits: 0 },
        ..
    } = test
    else {
        return false;
    };
    match cond {
        Cond::Eq => same(x.yes, imm(0)) && same(x.no, lhs),
        Cond::Ne => same(x.no, imm(0)) && same(x.yes, lhs),
        _ => false,
    }
}

/// How many rows are read for a second choice.
const MAX_ROWS: u32 = 64;

/// Whether a select of the block has `x` on a side, as where a count takes two tests.
fn is_picked_again(f: &Func, b: Label, x: Reg) -> bool {
    let insts = f.blocks[b.id as usize % BLOCKS].insts;
    for k in 0..insts.len.min(MAX_ROWS) {
        let row = insts.first as usize % INSTS + k as usize;
        if let Inst::Select { yes, no, .. } = f.insts[row % INSTS] {
            if same(yes, reg(x)) || same(no, reg(x)) {
                return true;
            }
        }
    }
    false
}

/// Whether the sum pays. Where the test or a term waits for what the loop carries, the choice
/// between the finished sums leaves the shorter chain.
fn pays(w: &Walk, dst: Reg, test: Test, x: Shared) -> bool
    requires { WalkOk w.now }
{
    if is_plain(test, x) {
        return true;
    }
    if is_imm(x.from) || selects::waits_for(w.out, &w.t.values, test, x.from) {
        return false;
    }
    let adds = x.op == BinOp::Add;
    let counts = adds && same_pair(x.yes, x.no, imm(1), imm(0));
    let Some(head) = carried(w, x.from, !adds) else {
        return counts;
    };
    // `vector` takes such a count of 64 bits as it stands, and the last walk knows what the phi fits.
    if counts {
        return w.stage == Stage::Last || x.s == Size::S32 || is_picked_again(w.f, w.block, dst);
    }
    let (lhs, rhs) = sides(test);
    let read = [lhs, rhs, x.yes, x.no];
    !any_follows(w.out, &w.t.values, read, head)
}

/// What is added to `from` to give `a`.
fn added(w: &Walk, by: BinOp, s: Size, a: Operand, from: Operand) -> Option<Operand>
    requires { WalkOk w.now × Live (out_of w.now) a × Gathers by }
    ensures { AddedTo w.now by s a from result }
{
    if same(a, from) {
        let fits = w.t.values.known_of(a).fits(word::width_of(s));
        return if fits { Some(imm(0)) } else { None };
    }
    let Inst::Bin {
        op,
        s: size,
        lhs,
        rhs,
        ..
    } = def(w.out, &w.t.values, a)
    else {
        return None;
    };
    if op != by {
        return None;
    }
    if size != s {
        return None;
    }
    if same(lhs, from) {
        return Some(rhs);
    }
    if same(rhs, from) { Some(lhs) } else { None }
}

/// Whether the side may not fit a narrow type that the common term fits. The choice then stays,
/// since a later walk may learn that the side fits, and would not learn it of a new sum.
fn outgrows(v: &Values, from: Operand, side: Operand) -> bool
    requires { InTable from × InTable side }
{
    let (term, sum) = (v.known_of(from), v.known_of(side));
    (term.fits(Width::W8) && !sum.fits(Width::W8))
        || (term.fits(Width::W16) && !sum.fits(Width::W16))
}

fn gathers(op: BinOp) -> bool
    ensures { T result → Gathers op }
{
    match op {
        BinOp::Add | BinOp::Xor | BinOp::Or => true,
        _ => false,
    }
}

fn shared_as(
    w: &Walk,
    dst: Reg,
    test: Test,
    op: BinOp,
    s: Size,
    from: Operand,
    a: Operand,
    b: Operand,
) -> Option<Shared>
    requires { WalkOk w.now × Live (out_of w.now) a × Live (out_of w.now) b × Gathers op }
    ensures { SharedBy w.now a b result }
{
    let yes = added(w, op, s, a, from)?;
    let no = added(w, op, s, b, from)?;
    if outgrows(&w.t.values, from, a) || outgrows(&w.t.values, from, b) {
        return None;
    }
    let found = Shared {
        op,
        s,
        from,
        yes,
        no,
    };
    if pays(w, dst, test, found) {
        Some(found)
    } else {
        None
    }
}

/// The term of `sum` that both sides have.
fn shared_with(
    w: &Walk,
    dst: Reg,
    test: Test,
    sum: Operand,
    a: Operand,
    b: Operand,
) -> Option<Shared>
    requires { WalkOk w.now × Live (out_of w.now) a × Live (out_of w.now) b }
    ensures { SharedBy w.now a b result }
{
    let Inst::Bin {
        op,
        s,
        lhs,
        rhs,
        ..
    } = writer(w.out, &w.t.values, sum)
    else {
        return None;
    };
    if !gathers(op) {
        return None;
    }
    match shared_as(w, dst, test, op, s, lhs, a, b) {
        Some(found) => Some(found),
        None => shared_as(w, dst, test, op, s, rhs, a, b),
    }
}

pub fn common(w: &Walk, dst: Reg, test: Test, a: Operand, b: Operand) -> Option<Shared>
    requires {
        WalkOk w.now
        × (dst.id < (out_of w.now).nregs)
        × Live (out_of w.now) a
        × Live (out_of w.now) b
    }
    ensures { SharedBy w.now a b result }
{
    if class(w.out, dst) != Class::Int {
        return None;
    }
    match shared_with(w, dst, test, a, a, b) {
        Some(found) => Some(found),
        None => shared_with(w, dst, test, b, a, b),
    }
}

pub fn sum(w: &mut Walk, dst: Reg, test: Test, a: Operand, b: Operand, x: Shared) -> Operand
    requires {
        WalkOk w.old
        × (dst.id < (out_of w.old).nregs)
        × LiveTest (out_of w.old) test
        × Live (out_of w.old) a
        × Live (out_of w.old) b
        × SharedBy w.old a b (Option.some x)
    }
    ensures {
        Valued w.old w.new
          (Dest.Reg dst)
          (Selecting test a b)
          (inst_word (Inst.Select test dst a b))
          result
    }
{
    let k = w.t.values.known_of(a).join(w.t.values.known_of(b));
    let term = pick(w, test, x.yes, x.no);
    let value = arith::bin(w, Dest::Reg { reg: dst }, x.op, x.s, x.from, term);
    w.narrow(value, k);
    value
}
