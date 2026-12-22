// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The state of the walk, and how a rule inspects values and creates them.

ghost { from Rattle.mid.specs.Shape use InstRuns };
ghost { from Rattle.mid.specs.TheConstants use BLOCKS, REGS };
ghost { from Rattle.mid.types use Operand, Reg-Type as Reg };
ghost { from Rattle.simplify.specs.Walk.Between use Framed, ValuesMoved };
ghost { from Rattle.simplify.specs.Walk.Conditions use HeldTest, LiveTest };
ghost { from Rattle.simplify.specs.Walk.Known use Ordered, k_of };
ghost { from Rattle.simplify.specs.Walk.Table use inst_of };
ghost {
  from Rattle.simplify.specs.Walk.Told use
    Aimed, Cleared, HeldExpr, HeldIn, KeyFits, Live, Narrows, Noted, Pushed, Registered, Setup,
    TablesOk, Targeted, ValueOf, WalkOk, no_reg, out_of, values_of
};
ghost { from Rattle.simplify.specs.Walk.Values use Reset, Undone, ValuesOk, any_known };
ghost { from Rattle.simplify.types use walk-state-Dest as Dest };
ghost { from Rattle.simplify_theory.specs.Uses use All, inputs };

use crate::analyses::Analyses;
use crate::link::Link;
use crate::ssa::roles::{Role, Roles};
use crate::values::known;
use crate::values::known::Known;
use crate::walk::chains::arrivals::Arrivals;
use crate::walk::deciding::{gaps, reach};
use crate::walk::lanes::places::Places;
use crate::walk::tables::value_table::{Change, Expr, Key};
use crate::walk::tables::values::Values;
use crate::walk::tables::{edges, phis, value_table};
use crate::walk::{memory, threading};
use ids::{Class, Label};
use machine::{Size, Width};
use mid::{
    Addr, BLOCKS, Base, Cond, Func, INSTS, Index, Inst, LaneSet, Operand, REGS, Reg, Term, Test,
    ThreeOp,
};
use mid_func::operand::{imm, is_imm, reg};
use mid_func::{build, lanes};
use support::word;

#[derive(Drop)]
pub struct Tables {
    pub values: Values,
    pub table: value_table::Table,
    pub phis: phis::Tables,
    pub edges: edges::Tables,
    pub threading: threading::Copies,
    pub hints: gaps::Hints,
    pub signed: reach::Hints,
    /// Which chains this walk reorders.
    pub arrivals: Arrivals,
    /// The operations on lanes that the machine has.
    pub lanes: LaneSet,
    /// The blocks whose operations on `f32` the walk writes as lines on lanes.
    pub raised: [bool; BLOCKS],
    /// The registers that read a counter whose step and test the walk writes on whole words.
    pub counters: [bool; REGS],
    pub places: Places,
    /// An input or a memory was not as claimed, so the output was given up.
    pub claim_failed: bool,
}

impl Tables {
    /// A hint that another function left may hold by chance.
    pub fn forget_hints(&mut self)
        requires { TablesOk self.old }
        ensures { TablesOk self.new }
    {
        let (w, none) = (Width::W8, Reg { id: 0 });
        let (lhs, rhs) = (none, none);
        self.hints.newest = [gaps::Hint { w, lhs, rhs }; gaps::SLOTS];
        self.hints.older = [gaps::Hint { w, lhs, rhs }; gaps::SLOTS];
        self.signed.upper = [Operand::Imm { bits: 0 }; reach::SLOTS];
        self.signed.lower = [Operand::Imm { bits: 0 }; reach::SLOTS];
    }

    /// Whether the last walk wrote the rows of that phi.
    pub fn met_phi(&self, nth: u32) -> bool {
        (nth as usize) < self.places.walked.phis
    }

    pub fn is_counter(&self, a: Operand) -> bool {
        match a {
            Operand::Reg { reg } => self.counters[reg.id as usize % REGS],
            Operand::Imm { .. } => false,
        }
    }

    /// Whether the walk writes the block's operations on `f32` as lines on lanes.
    pub fn is_raised(&self, b: Label) -> bool
        requires { b.id < BLOCKS }
    {
        self.raised[b.id as usize]
    }
}

/// Whether another walk follows. The last one keeps no `AssumeFits`, but for those it writes.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Stage {
    Early,
    Last,
}

/// How a walk ended. Only a whole output may replace the function.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Walked {
    Whole,
    ClaimFailed,
    NoRoom,
}

#[derive(Drop)]
pub struct Walk<'a> {
    pub f: &'a Func,
    pub out: &'a mut Func,
    pub analyses: &'a Analyses,
    pub roles: &'a mut Roles,
    pub t: &'a mut Tables,
    pub stage: Stage,
    pub block: Label,
    /// The current version of memory, and the number of versions so far.
    pub version: memory::Version,
    pub versions: u64,
}

/// The register to write, if a rule emits an instruction.
#[derive(Clone, Copy)]
pub enum Dest {
    Reg { reg: Reg },
    Fresh,
}

impl Walk<'_> {
    pub fn reset(&mut self)
        requires { Setup self.old }
        ensures { WalkOk self.new × Cleared self.old self.new }
    {
        for r in 0..self.f.nregs {
            unknown(&mut self.t.values, Reg { id: r as u32 });
        }
        self.t.values.nlog = 0;
        self.t.values.keeps_extensions = self.stage == Stage::Early;
        self.t.table.clear(2 * self.f.ninsts);
    }

    pub fn target(&mut self, dest: Dest) -> Reg
        requires { WalkOk self.old × Aimed (out_of self.old) dest }
        ensures {
            WalkOk self.new
            × Targeted self.old self.new dest result
            × (result.id < (out_of self.new).nregs)
        }
    {
        match dest {
            Dest::Reg { reg } => reg,
            Dest::Fresh => {
                let had = self.out.nregs;
                let reg = build::fresh(self.out, Class::Int);
                unknown(&mut self.t.values, reg);
                // Where no register is left, `reg` is 0, whose role the source still needs.
                if self.out.nregs > had {
                    self.roles.of[reg.id as usize] = Role::Value;
                }
                reg
            }
        }
    }

    /// As `target`, for a word of lanes.
    pub fn target_float(&mut self, dest: Dest) -> Reg
        requires { WalkOk self.old × Aimed (out_of self.old) dest }
        ensures {
            WalkOk self.new
            × Targeted self.old self.new dest result
            × (result.id < (out_of self.new).nregs)
        }
    {
        match dest {
            Dest::Reg { reg } => reg,
            Dest::Fresh => {
                let had = self.out.nregs;
                let reg = build::fresh(self.out, Class::Float);
                unknown(&mut self.t.values, reg);
                // Where no register is left, `reg` is 0, whose role the source still needs.
                if self.out.nregs > had {
                    self.roles.of[reg.id as usize] = Role::Value;
                }
                reg
            }
        }
    }

    /// Adds `k` to what is known of the operand, in the code that this point dominates.
    pub fn narrow(&mut self, operand: Operand, k: Known)
        requires { WalkOk self.old × Live (out_of self.old) operand }
        ensures { WalkOk self.new × Narrows self.old self.new operand k }
    {
        self.t.values.narrow(operand, k);
    }

    /// Records on the log that the operand is in scope, until the log is undone.
    pub fn keep(&mut self, operand: Operand)
        requires { WalkOk self.old × Live (out_of self.old) operand }
        ensures { WalkOk self.new × Narrows self.old self.new operand any_known }
    {
        self.t.values.keep(operand);
    }

    pub fn undo_to(&mut self, mark: usize)
        requires { WalkOk self.old × (mark ≤ (values_of self.old).nlog) }
        ensures {
            WalkOk self.new
            × Undone (values_of self.old) (values_of self.new) mark
            × ValuesMoved self.old self.new
            × Framed self.old self.new
        }
    {
        self.t.values.undo_to(mark);
    }

    /// Emits the instruction, which writes `dst`.
    pub fn define(&mut self, inst: Inst, dst: Reg, k: Known) -> Operand
        requires {
            WalkOk self.old
            × All (Live (out_of self.old)) (inputs inst)
            × (dst.id < (out_of self.old).nregs)
            × Ordered (k_of k)
            × InstRuns (out_of self.old) inst
        }
        ensures {
            (result ≡ Operand.Reg dst) × WalkOk self.new × Pushed self.old self.new inst dst k
        }
    {
        build::push(self.out, inst);
        if !self.out.full {
            let row = (self.out.ninsts - 1) as u32;
            self.t.values.wrote(dst, row, k, self.block);
        }
        reg(dst)
    }

    #[inline(always)]
    pub fn remember(&mut self, key: Key, value: Operand)
        requires { WalkOk self.old × Live (out_of self.old) value × KeyFits key value }
        ensures { WalkOk self.new × Noted self.old self.new key value }
    {
        let h = key.hash();
        self.remember_by(key, h, value);
    }

    /// The same by the key's hash.
    #[inline(always)]
    fn remember_by(&mut self, key: Key, h: u64, value: Operand)
        requires { WalkOk self.old × Live (out_of self.old) value × KeyFits key value }
        ensures { WalkOk self.new × Noted self.old self.new key value }
    {
        self.t
            .table
            .add_by(&self.analyses.dom, key, h, value, self.block);
    }

    /// Returns the value of the expression: a constant, an existing register, or a new
    /// instruction's.
    pub fn value(&mut self, dest: Dest, expr: Expr, k: Known) -> Operand
        requires {
            WalkOk self.old
            × Aimed (out_of self.old) dest
            × All (Live (out_of self.old)) (inputs (inst_of expr no_reg))
            × Ordered (k_of k)
        }
        ensures { ValueOf self.old self.new dest expr k result }
    {
        if k.is_exact() {
            return imm(k.lo);
        }
        reg(register_for(self, dest, expr, k))
    }
}

fn unknown(v: &mut Values, reg: Reg)
    requires { ValuesOk v.old × (reg.id < REGS) }
    ensures { Reset v.old v.new reg }
{
    v.names[reg.id as usize] = reg;
    v.known[reg.id as usize] = known::ANY;
    v.writer[reg.id as usize] = Link::End;
    v.home[reg.id as usize] = Label { id: 0 };
}

pub fn in_reg(w: &mut Walk, dest: Dest, operand: Operand) -> Reg
    requires { WalkOk w.old × Aimed (out_of w.old) dest × Live (out_of w.old) operand }
    ensures {
        HeldIn w.old w.new dest operand (Operand.Reg result)
        × ((x : Reg) → operand ≡ Operand.Reg x → (w.new ≡ w.old) × (result ≡ x))
    }
{
    match operand {
        Operand::Reg { reg } => reg,
        Operand::Imm { bits } => register_for_number(w, dest, bits),
    }
}

/// As `register_for`, for a number, which has no operand to hold first.
fn register_for_number(w: &mut Walk, dest: Dest, bits: u64) -> Reg
    requires { WalkOk w.old × Aimed (out_of w.old) dest }
    ensures { HeldIn w.old w.new dest (Operand.Imm bits) (Operand.Reg result) }
{
    let expr = Expr::Const { bits };
    let k = known::exactly(bits);
    let key = Key::Pure { expr };
    let h = key.hash();
    if let Some(Operand::Reg { reg: found }) = w.t.table.find_by(&w.analyses.dom, &key, h, w.block)
    {
        w.narrow(reg(found), k);
        return found;
    }
    let dst = w.target(dest);
    w.remember_by(key, h, reg(dst));
    w.define(inst_of(expr, dst), dst, k);
    dst
}

/// Whether the test compares the flag with another register, as a test for overflow does.
fn compares_flag(test: Test, flag: Reg) -> bool {
    match test {
        Test::Int {
            cond: Cond::Eq | Cond::Ne,
            lhs: Operand::Reg { reg: one },
            rhs: Operand::Reg { reg: other },
            ..
        } => one.id == flag.id || other.id == flag.id,
        _ => false,
    }
}

/// Whether the block's branch or one of its lines makes such a test. A flag with no name is made for
/// one.
fn tells_overflow(f: &Func, at: Label, dest: Dest) -> bool {
    let Dest::Reg { reg: flag } = dest else {
        return true;
    };
    let block = f.blocks[at.id as usize % BLOCKS];
    if let Term::Branch { test, .. } = block.term {
        if compares_flag(test, flag) {
            return true;
        }
    }
    for k in 0..block.insts.len {
        let inst = f.insts[(block.insts.first as usize + k as usize) % INSTS];
        if let Inst::Select { test, .. } | Inst::Set { test, .. } = inst {
            if compares_flag(test, flag) {
                return true;
            }
        }
    }
    false
}

/// Whether the block's last row so far is a flag of signed order. Where that flag was found, the
/// whole test was made before.
fn follows_order(out: &Func, at: Label) -> bool {
    let first = out.blocks[at.id as usize % BLOCKS].insts.first as usize;
    if out.ninsts <= first {
        return false;
    }
    let last = out.insts[(out.ninsts - 1) % INSTS];
    match last {
        Inst::Set {
            test: Test::Int { cond, rhs, .. },
            ..
        } => cond == Cond::Sgt || (cond == Cond::Slt && !is_imm(rhs)),
        _ => false,
    }
}

/// Whether the value is better made again than taken from `found`. `either` parts a branch on a NaN
/// only where its own block makes both tests, and once it is parted, most turns make neither.
/// Selection folds the flag of a sign into a test for overflow that alone reads it. `ends` joins
/// only blocks that make the addresses they read.
fn is_made_anew(w: &Walk, dest: Dest, expr: Expr, found: Reg) -> bool {
    match expr {
        Expr::Set {
            test: Test::Float { lhs, rhs, .. },
        } => lhs.id == rhs.id && w.t.values.home[found.id as usize % REGS].id != w.block.id,
        Expr::Set {
            test: Test::Int {
                cond: Cond::Slt,
                rhs: Operand::Imm { bits: 0 },
                ..
            },
        } => follows_order(w.out, w.block) && tells_overflow(w.f, w.block, dest),
        Expr::Address { .. }
        | Expr::Lea {
            addr: Addr {
                base: Base::Area,
                index: Index::None,
                ..
            },
        } => {
            matches!(w.f.blocks[w.block.id as usize % BLOCKS].term, Term::Stuck)
                && w.t.values.home[found.id as usize % REGS].id != w.block.id
        }
        _ => false,
    }
}

#[inline(always)]
fn register_for(w: &mut Walk, dest: Dest, expr: Expr, k: Known) -> Reg
    requires {
        WalkOk w.old
        × Aimed (out_of w.old) dest
        × All (Live (out_of w.old)) (inputs (inst_of expr no_reg))
        × Ordered (k_of k)
    }
    ensures { Registered w.old w.new dest expr k result }
{
    let key = Key::Pure { expr };
    let h = key.hash();
    if let Some(Operand::Reg { reg: found }) = w.t.table.find_by(&w.analyses.dom, &key, h, w.block)
    {
        if !is_made_anew(w, dest, expr, found) {
            w.narrow(reg(found), k);
            return found;
        }
    }
    let emitted = with_constants_held(w, expr);
    let dst = w.target(dest);
    w.remember_by(key, h, reg(dst));
    w.define(inst_of(emitted, dst), dst, k);
    dst
}

fn inst_of(expr: Expr, dst: Reg) -> Inst
    ensures { result ≡ inst_of expr dst }
{
    match expr {
        Expr::Const { bits } => Inst::Move {
            dst,
            src: imm(bits),
        },
        Expr::Bin { op, s, lhs, rhs } => Inst::Bin {
            op,
            s,
            dst,
            lhs,
            rhs,
        },
        Expr::Un { op, s, src } => Inst::Un { op, s, dst, src },
        Expr::Zext { from, src } => Inst::Zext { from, dst, src },
        Expr::Sext { from, to, src } => Inst::Sext { from, to, dst, src },
        Expr::Set { test } => Inst::Set { test, dst },
        Expr::Lea { addr } => Inst::Lea { dst, addr },
        Expr::Address { at } => Inst::Address { dst, at },
        Expr::Float { of } => Inst::FloatBin {
            op: of.op,
            f: of.f,
            dst,
            lhs: of.lhs,
            rhs: of.rhs,
        },
        Expr::Changed { by, src } => match by {
            Change::ToFloat { f, s } => Inst::IntToFloat { f, s, dst, src },
            Change::ToInt { f, s } => Inst::FloatToInt { f, s, dst, src },
            Change::ToFormat { to } => Inst::FloatToFloat { to, dst, src },
            Change::Negate { f } => Inst::FloatNeg { f, dst, src },
        },
        Expr::Fused { f, a, b, c } => Inst::Three {
            op: ThreeOp::Fma { f },
            dst,
            a,
            b,
            c,
        },
        Expr::Limb { of, carry: false } => Inst::Three {
            op: ThreeOp::Sum { less: of.less },
            dst,
            a: of.a,
            b: of.b,
            c: of.c,
        },
        Expr::Limb { of, carry: true } => Inst::Three {
            op: ThreeOp::Carry { less: of.less },
            dst,
            a: of.a,
            b: of.b,
            c: of.c,
        },
        Expr::Divided {
            rest,
            high,
            low,
            by,
        } => Inst::Three {
            op: ThreeOp::Divide { rest },
            dst,
            a: high,
            b: low,
            c: by,
        },
    }
}

/// Whether the operand is to stay a number. The steps before the last walk know more of a number
/// than of a register from outside the loop, and `vector` fits its lanes to one of 32 bits.
fn waits(stage: Stage, operand: Operand) -> bool {
    match operand {
        Operand::Imm { bits } => stage == Stage::Early && bits <= u32::MAX as u64,
        Operand::Reg { .. } => false,
    }
}

/// Inside a loop, puts a constant in a register, so that it can be hoisted, unless it waits.
pub fn held(w: &mut Walk, operand: Operand) -> Operand
    requires { WalkOk w.old × Live (out_of w.old) operand }
    ensures { HeldIn w.old w.new Dest.Fresh operand result }
{
    if w.analyses.loops.depth[w.block.id as usize] > 0 && !waits(w.stage, operand) {
        reg(in_reg(w, Dest::Fresh, operand))
    } else {
        operand
    }
}

/// The rows of a block from which the last walk holds a number of over 32 bits in a register.
const LONG_BLOCK: u32 = 64;

/// Whether the number goes in a register outside loops too: each use would set it again, in ten
/// bytes.
fn holds_long(w: &Walk, bits: u64) -> bool
    requires { WalkOk w.now }
{
    let block = w.block.id as usize;
    bits > 0xFFFF_FFFF
        && w.stage == Stage::Last
        && block < BLOCKS
        && w.f.blocks[block].insts.len >= LONG_BLOCK
}

/// Like `held`, but only for a constant that does not fit an instruction's 32 bits.
pub fn held_if_wide(w: &mut Walk, s: Size, operand: Operand) -> Operand
    requires { WalkOk w.old × Live (out_of w.old) operand }
    ensures { HeldIn w.old w.new Dest.Fresh operand result }
{
    match operand {
        Operand::Imm { bits } => if s == Size::S64 && !word::fits_i32(bits) {
            if holds_long(w, bits) {
                return reg(in_reg(w, Dest::Fresh, operand));
            }
            held(w, operand)
        } else {
            operand
        },
        Operand::Reg { .. } => operand,
    }
}

pub fn test_held(w: &mut Walk, test: Test) -> Test
    requires { WalkOk w.old × LiveTest (out_of w.old) test }
    ensures { HeldTest w.old w.new test result }
{
    match test {
        Test::Int {
            cond,
            w: width,
            lhs,
            rhs,
        } => Test::Int {
            cond,
            w: width,
            lhs,
            rhs: held_if_wide(w, word::size_for(width), rhs),
        },
        Test::Float { .. } => test,
    }
}

fn with_constants_held(w: &mut Walk, expr: Expr) -> Expr
    requires { WalkOk w.old × All (Live (out_of w.old)) (inputs (inst_of expr no_reg)) }
    ensures { HeldExpr w.old w.new expr result }
{
    match expr {
        Expr::Bin { op, s, lhs, rhs } => Expr::Bin {
            op,
            s,
            lhs,
            rhs: held_if_wide(w, s, rhs),
        },
        Expr::Set { test } => Expr::Set {
            test: test_held(w, test),
        },
        _ => expr,
    }
}
