// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Runs a block on what an edge tells, to see what becomes of each line.

ghost { from Rattle.mid.specs.Shape use Below as Below_, operand_regs };
ghost { from Rattle.mid.specs.TheConstants use REGS };
ghost { from Rattle.mid.types use Inst, Operand };
ghost { from Rattle.simplify.specs.Kept use Good };
ghost { from Rattle.simplify.specs.Renaming use name_of };
ghost { from Rattle.simplify.specs.Walk.Between use Framed };
ghost { from Rattle.simplify.specs.Walk.Known use Ordered, k_of };
ghost { from Rattle.simplify.specs.Walk.Renameable use Renameable };
ghost { from Rattle.simplify.specs.Walk.Told use WalkOk, out_of };
ghost {
  from Rattle.simplify.specs.Walk.Trying use
    InstIn, KeepsTry, LiveIfSome, OwnBlock, OwnInst, OwnNamed, RunIn, SameCount, TrialOk, Trying,
    WrittenBy
};
ghost { from Rattle.simplify.specs.Walk.Values use InTable, ValuesOk };
ghost { from Rattle.simplify.types use walk-state-Walk as Walk };
ghost { from Rattle.walk_theory.specs.Renames use on_operand };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::edit::{renamed_addr, renamed_operand, renamed_test};
use crate::link::Link;
use crate::ssa::roles::Role;
use crate::values::known;
use crate::values::known::{Known, Truth};
use crate::walk::deciding::conditions::{decide, simplest};
use crate::walk::state::Walk;
use crate::walk::tables::value_table::{Expr, Key};
use crate::walk::tables::values::Values;
use crate::walk::threading::{
    Fate, MAX_COST, MAX_RENAMED, Price, Saved, aims_fill, is_fill, is_told,
};
use crate::walk::words::above::low_side;
use ids::Label;
use machine::{Size, Width};
use mid::{Base, BinOp, Cond, Inst, Operand, REGS, Reg, Test};
use mid_func::operand::{imm, reg};
use support::word;

/// Evaluates the block abstractly, and adds what a copy of it comes to.
#[inline(always)]
pub fn evaluate(w: &mut Walk, b: Label, price: &mut Price)
    requires { WalkOk w.old × RunIn w.old b × TrialOk w.old × Good w.old.f.now }
    ensures {
        WalkOk w.new
        × KeepsTry w.old w.new (λ w₀. OwnBlock w₀ w.old b)
        × SameCount w.old w.new
        × TrialOk w.new
        × Framed w.old w.new
    }
{
    let insts = w.f.blocks[b.id as usize].insts;
    let mut k = 0;
    while k < insts.len && price.cost <= MAX_COST {
        let inst = w.f.insts[(insts.first + k) as usize];
        let fate = evaluate_line(w, inst, price.writes.sought(&inst));
        price.add(if is_told(w.f, insts, k) || aims_fill(w.f, insts, k) {
            Fate::Free
        } else {
            fate
        });
        price.writes.note(&inst);
        k += 1;
    }
}

fn known_now(v: &Values, operand: Operand) -> known::Known
    requires {
        ValuesOk v.now
        × Below_ REGS (operand_regs operand)
        × InTable (on_operand (name_of v.now.names) operand)
    }
    ensures { Ordered (k_of result) }
{
    v.known_of(renamed_operand(&v.names, operand))
}

/// Whether the try found the operand a number, though no walked block writes it.
fn is_picked(v: &Values, operand: Operand) -> bool
    requires {
        ValuesOk v.now
        × Below_ REGS (operand_regs operand)
        × InTable (on_operand (name_of v.now.names) operand)
    }
{
    let Operand::Reg { reg: r } = operand else {
        return false;
    };
    match v.writer[r.id as usize] {
        Link::Row { .. } => false,
        Link::End => known_now(v, operand).is_exact(),
    }
}

fn fate_of_bin(v: &Values, op: BinOp, res: known::Known, lhs: Operand, rhs: Operand) -> Fate
    requires {
        ValuesOk v.now
        × Below_ REGS (operand_regs lhs)
        × InTable (on_operand (name_of v.now.names) lhs)
        × Below_ REGS (operand_regs rhs)
        × InTable (on_operand (name_of v.now.names) rhs)
    }
{
    let has_zero = known_now(v, lhs).hi == 0 || known_now(v, rhs).hi == 0;
    if res.is_exact() || (op == BinOp::Or && has_zero) {
        Fate::Folds
    } else if is_picked(v, lhs) || is_picked(v, rhs) {
        Fate::Picks
    } else {
        Fate::Stays
    }
}

fn fate_of_bulk(v: &Values, inst: &Inst, len: Reg, most: u64) -> Fate
    requires {
        ValuesOk v.now
        × Below_ REGS (operand_regs (Operand.Reg len))
        × InTable (on_operand (name_of v.now.names) (Operand.Reg len))
    }
{
    if is_fill(inst) && is_picked(v, reg(len)) && known_now(v, reg(len)).lo == most {
        Fate::Fills
    } else {
        Fate::Stays
    }
}

/// Where the value table would hold what the line computes, by the names of the try.
pub fn key_of(w: &Walk, inst: Inst) -> Option<Key>
    requires { WalkOk w.now × InstIn w.now.f.now inst }
{
    let names = &w.t.values.names;
    let expr = match inst {
        Inst::Bin {
            op,
            s,
            lhs,
            rhs,
            ..
        } => Expr::Bin {
            op,
            s,
            lhs: renamed_operand(names, lhs),
            rhs: renamed_operand(names, rhs),
        },
        Inst::Un { op, s, src, .. } => Expr::Un {
            op,
            s,
            src: names[src.id as usize],
        },
        Inst::Zext { from, src, .. } => Expr::Zext {
            from,
            src: names[src.id as usize],
        },
        Inst::Lea { addr, .. } => Expr::Lea {
            addr: renamed_addr(names, addr),
        },
        Inst::Load {
            w: width,
            dst,
            addr,
        } => {
            return Some(Key::Load {
                w: width,
                addr: renamed_addr(names, addr),
                class: w.out.classes[dst.id as usize],
                version: w.version.nth,
            });
        }
        _ => return None,
    };
    Some(Key::Pure { expr })
}

/// What a narrower load gives where a number of `wide` bits was stored at the same address: its low
/// bits. A tag that was stored with its padding is the usual case. A number in the function's own
/// area is left out, since copying the ways that set such a tag can cost a loop its registers.
fn part_of_number(w: &Walk, key: Key, wide: Width) -> Option<Operand>
    requires { WalkOk w.now }
    ensures { LiveIfSome (out_of w.now) result }
{
    let Key::Load {
        w: width,
        addr,
        class,
        version,
    } = key
    else {
        return None;
    };
    let Base::Reg { .. } = addr.base else {
        return None;
    };
    let whole = Key::Load {
        w: wide,
        addr,
        class,
        version,
    };
    let Some(Operand::Imm { bits }) = w.t.table.find(&w.analyses.dom, &whole, w.block) else {
        return None;
    };
    if word::bits(width) < word::bits(wide) {
        Some(imm(word::low(width, bits)))
    } else {
        None
    }
}

/// What the line gives, if a block above the edge holds it.
fn held_value(w: &Walk, inst: Inst) -> Option<Operand>
    requires { WalkOk w.now × InstIn w.now.f.now inst }
    ensures { LiveIfSome (out_of w.now) result }
{
    let key = key_of(w, inst)?;
    let found = w.t.table.find(&w.analyses.dom, &key, w.block);
    if let Some(_) = found {
        return found;
    }
    match part_of_number(w, key, Width::W64) {
        None => part_of_number(w, key, Width::W32),
        part => part,
    }
}

/// Whether the try may let `dst` stand for `held`.
fn may_rename(w: &Walk, dst: Reg, held: Reg) -> bool
    requires {
        WalkOk w.now
        × TrialOk w.now
        × (dst.id < w.now.f.now.nregs)
        × (held.id < (out_of w.now).nregs)
    }
    ensures { T result → Renameable w.now dst held }
{
    w.t.threading.nrenamed < MAX_RENAMED && w.t.values.names[dst.id as usize].id == dst.id
}

pub fn rename(w: &mut Walk, dst: Reg, held: Reg)
    requires { WalkOk w.old × TrialOk w.old × Renameable w.old dst held }
    ensures {
        WalkOk w.new
        × ((u : Walk) → Trying u w.old → Trying u w.new)
        × SameCount w.old w.new
        × TrialOk w.new
        × Framed w.old w.new
    }
{
    w.t.threading.renamed[w.t.threading.nrenamed] = dst;
    w.t.threading.nrenamed += 1;
    w.t.values.names[dst.id as usize] = held;
}

/// Lets `dst` stand for what a block above the edge holds. Returns whether it did.
fn take_held(w: &mut Walk, inst: Inst, dst: Reg) -> bool
    requires {
        WalkOk w.old × TrialOk w.old × InstIn w.old.f.now inst × (dst.id < w.old.f.now.nregs)
    }
    ensures {
        WalkOk w.new
        × ((u : Walk) → Trying u w.old → Trying u w.new)
        × SameCount w.old w.new
        × TrialOk w.new
        × Framed w.old w.new
        × (result ≡ false → w.new ≡ w.old)
    }
{
    match held_value(w, inst) {
        Some(Operand::Imm { bits }) => {
            w.narrow(reg(dst), known::exactly(bits));
            true
        }
        Some(Operand::Reg { reg: held }) if may_rename(w, dst, held) => {
            rename(w, dst, held);
            true
        }
        _ => false,
    }
}

/// A difference of words that the edge knows to differ is not 0.
fn past_zero(w: &Walk, op: BinOp, s: Size, lhs: Operand, rhs: Operand, k: Known) -> Known
    requires { WalkOk w.now × Below_ w.now.f.now.nregs (operand_regs lhs ++ operand_regs rhs) }
{
    if op != BinOp::Sub || s != Size::S64 {
        return k;
    }
    let test = Test::Int {
        cond: Cond::Eq,
        w: Width::W64,
        lhs,
        rhs,
    };
    let renamed = renamed_test(&w.t.values.names, test);
    if decide(w.t, &w.analyses.dom, w.block, renamed) == Truth::Fails {
        k.meet(known::range(1, u64::MAX))
    } else {
        k
    }
}

/// A line whose value a block above the edge holds folds away. `sought` is its register, if that is
/// to be asked.
fn evaluate_line(w: &mut Walk, inst: Inst, sought: Option<Reg>) -> Fate
    requires {
        WalkOk w.old × TrialOk w.old × InstIn w.old.f.now inst × WrittenBy w.old.f.now inst sought
    }
    ensures {
        WalkOk w.new
        × KeepsTry w.old w.new (λ w₀. OwnInst w₀ w.old inst)
        × SameCount w.old w.new
        × TrialOk w.new
        × Framed w.old w.new
    }
{
    if let Some(dst) = sought {
        if take_held(w, inst, dst) {
            return Fate::Folds;
        }
    }
    evaluate_inst(w, inst)
}

fn evaluate_inst(w: &mut Walk, inst: Inst) -> Fate
    requires { WalkOk w.old × TrialOk w.old × InstIn w.old.f.now inst }
    ensures {
        WalkOk w.new
        × KeepsTry w.old w.new (λ w₀. OwnInst w₀ w.old inst)
        × SameCount w.old w.new
        × TrialOk w.new
        × Framed w.old w.new
    }
{
    match inst {
        Inst::Nop | Inst::AssumeFits { .. } | Inst::AssumeIs { .. } | Inst::Havoc { .. } =>
            Fate::Free,
        Inst::Move { dst, src } => evaluate_move(w, dst, src),
        Inst::Call { .. } => Fate::Forbids,
        Inst::Bulk { len, within, .. } => fate_of_bulk(&w.t.values, &inst, len, within.most),
        Inst::Bin {
            op,
            s,
            dst,
            lhs,
            rhs,
        } => {
            let k = known::bin(
                op,
                s,
                known_now(&w.t.values, lhs),
                known_now(&w.t.values, rhs),
            );
            let fate = fate_of_bin(&w.t.values, op, k, lhs, rhs);
            let k = past_zero(w, op, s, lhs, rhs, k);
            w.narrow(reg(dst), k);
            fate
        }
        Inst::Zext { from, dst, src } => {
            let named = renamed_operand(&w.t.values.names, reg(src));
            let side = low_side(w.out, &w.t.values, from, named);
            let k = known::low(from, w.t.values.known_of(side));
            w.narrow(reg(dst), k);
            Fate::Stays
        }
        Inst::Set { test, dst } => {
            let renamed = renamed_test(&w.t.values.names, test);
            let plain = simplest(w.out, &w.t.values, renamed);
            match decide(w.t, &w.analyses.dom, w.block, plain.test) {
                Truth::Holds => w.narrow(reg(dst), known::exactly(!plain.flipped as u64)),
                Truth::Fails => w.narrow(reg(dst), known::exactly(plain.flipped as u64)),
                Truth::Unknown => return Fate::Stays,
            }
            Fate::Folds
        }
        _ => Fate::Stays,
    }
}

fn evaluate_move(w: &mut Walk, dst: Reg, src: Operand) -> Fate
    requires { WalkOk w.old × TrialOk w.old × InstIn w.old.f.now (Inst.Move dst src) }
    ensures {
        WalkOk w.new
        × KeepsTry w.old w.new (λ w₀. OwnNamed w₀ w.old dst)
        × SameCount w.old w.new
        × TrialOk w.new
        × Framed w.old w.new
    }
{
    if let Role::Phi { nth, .. } = w.roles.of[dst.id as usize] {
        if w.t.threading.nsaved == MAX_RENAMED {
            return Fate::Forbids;
        }
        let was = w.t.phis.last[nth as usize];
        w.t.threading.saved[w.t.threading.nsaved] = Saved { nth, was };
        w.t.threading.nsaved += 1;
        w.t.phis.last[nth as usize] = renamed_operand(&w.t.values.names, src);
        return Fate::Free;
    }
    let mut value = renamed_operand(&w.t.values.names, src);
    if let Operand::Reg { reg: from } = src {
        if let Role::Phi { nth, .. } = w.roles.of[from.id as usize] {
            value = w.t.phis.last[nth as usize];
        }
    }
    match value {
        Operand::Imm { bits } => w.narrow(reg(dst), known::exactly(bits)),
        Operand::Reg { reg: from } => {
            if w.t.threading.nrenamed == MAX_RENAMED {
                return Fate::Forbids;
            }
            w.t.threading.renamed[w.t.threading.nrenamed] = dst;
            w.t.threading.nrenamed += 1;
            w.t.values.names[dst.id as usize] = from;
        }
    }
    Fate::Free
}
