//===- DAGCombiner.cpp - Implement a DAG node combiner --------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
// Modified by Anthropic, 2026-12-14

//! Rewrite rules for division. One that may trap stays, unless a loop keeps its divisor.

pub mod floats;
mod near;
pub mod remainders;
mod retries;
mod rows;

ghost { from Rattle.machine.types use Size };
ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid.specs.Meaning use operand };
ghost { from Rattle.mid.specs.TheConstants use BLOCKS, REGS };
ghost { from Rattle.mid.types use BinOp, DivOp, Inst, Operand };
ghost { from Rattle.simplify.specs.Rules.Products use OneBy, ShiftCount };
ghost { from Rattle.simplify.specs.View use Analyzed };
ghost { from Rattle.simplify.specs.Walk.Conditions use LiveTest, Selecting };
ghost { from Rattle.simplify.specs.Walk.Known use Ordered, k_of };
ghost {
  from Rattle.simplify.specs.Walk.Reading use
    DividesAs, Floored, PlainOp, QuotientFor, Reciprocated, SignedOp
};
ghost {
  from Rattle.simplify.specs.Walk.Told use
    Aimed, Both as Both_, Holding, Live, Readable as Readable_, Valued, WalkOk, inst_word, no_reg,
    out_of, values_of, word_of
};
ghost { from Rattle.simplify.specs.Walk.Told.Tables use HomeKnown, Placed };
ghost { from Rattle.simplify.specs.Walk.Values use InTable, ValuesOk };
ghost { from Rattle.walk_rules.specs.Lemmas.Arith use P };
ghost { from Rattle.walk_rules.specs.Lemmas.Arms.Kit use On };
ghost { from Rattle.walk_rules.specs.Lemmas.DivideByProduct use Reciprocal as Quotient };
ghost { from Rattle.walk_rules.specs.Words use at, low };
ghost { from RattleLemmas.Bits use count_ones as ones };

use crate::analyses::Analyses;
use crate::ssa::roles::Roles;
use crate::values::known;
use crate::values::known::Known;
use crate::walk::arith::{bin, plain, read_at, set, un, zext};
use crate::walk::divide::rows::{by_number, numbered};
use crate::walk::state::{Dest, Stage, Walk, held, in_reg, test_held};
use crate::walk::tables::values::{Values, def, resolved};
use crate::walk::words::extended::sext;
use ids::{ENTRY, Label};
use machine::{Size, Width};
use mid::{BLOCKS, BinOp, Cond, DivOp, Func, INSTS, Inst, Operand, REGS, Term, Test, UnOp};
use mid_flow::loops::{Loops, Within};
use mid_func::operand::{imm, is_imm, reg, same};
use support::word;

pub fn div(w: &mut Walk, dest: Dest, op: DivOp, s: Size, lhs: Operand, rhs: Operand) -> Operand
    requires {
        WalkOk w.old × Aimed (out_of w.old) dest × Live (out_of w.old) lhs × Live (out_of w.old) rhs
    }
    ensures {
        Valued w.old w.new dest (Both_ lhs rhs) (inst_word (Inst.Div op s no_reg lhs rhs)) result
    }
{
    let a = read_at(w.out, &w.t.values, s, lhs);
    let b = read_at(w.out, &w.t.values, s, rhs);
    let width = word::width_of(s);
    let ka = known::low(width, w.t.values.known_of(a));
    let kb = known::low(width, w.t.values.known_of(b));
    let plain_op = without_sign(op, width, ka, kb);
    let is_kept = is_from_above(&w.analyses.loops, &w.t.values, a, w.block);
    if plain_op == DivOp::Rem && !kb.is_exact() && !is_kept {
        if near::is_below(w, s, lhs, rhs) {
            return near::itself(w, dest, s, lhs, rhs);
        }
        if w.stage == Stage::Last && is_near(w.out, &w.t.values, a, b) {
            return rest(w, dest, s, lhs, rhs);
        }
        // Partial unrolling makes sums of a counter, so the last walk takes none for a step.
        if w.stage == Stage::Early && is_step(w.out, &w.t.values, s, a, b) {
            return of_step(w, dest, s, lhs, rhs);
        }
    }
    after_quotient(w, dest, plain_op, s, lhs, rhs)
}

/// The division that leaves this remainder.
pub fn quotient_for(op: DivOp) -> Option<DivOp>
    ensures { QuotientFor op result }
{
    match op {
        DivOp::Rem => Some(DivOp::Div),
        DivOp::SignedRem => Some(DivOp::SignedDiv),
        DivOp::Div | DivOp::SignedDiv => None,
    }
}

fn is_named(v: &Values, old: Operand, new: Operand) -> bool {
    match old {
        Operand::Reg { reg: r } => same(reg(v.names[r.id as usize % REGS]), new),
        Operand::Imm { .. } => same(old, new),
    }
}

/// How many rows of a block `has_quotient` reads.
const MAX_ROWS: u32 = 256;

/// Whether one of the block's first rows divides these operands by `op`, the second a register.
fn has_quotient(w: &Walk, op: DivOp, s: Size, a: Operand, b: Operand) -> bool {
    let insts = w.f.blocks[w.block.id as usize % BLOCKS].insts;
    for k in 0..insts.len.min(MAX_ROWS) {
        let inst = w.f.insts[(insts.first as usize + k as usize) % INSTS];
        if let Inst::Div {
            op: other,
            s: size,
            lhs,
            rhs,
            ..
        } = inst
        {
            let v = &w.t.values;
            let is_alike = other == op && size == s && !is_imm(rhs);
            if is_alike && is_named(v, lhs, a) && is_named(v, rhs, b) {
                return true;
            }
        }
    }
    false
}

/// A remainder whose quotient the block takes too has it written first, so that one division serves
/// both. Only the last walk does so: nothing bounds `a - q * b` as the divisor bounds a remainder.
fn after_quotient(
    w: &mut Walk,
    dest: Dest,
    op: DivOp,
    s: Size,
    lhs: Operand,
    rhs: Operand,
) -> Operand
    requires {
        WalkOk w.old × Aimed (out_of w.old) dest × Live (out_of w.old) lhs × Live (out_of w.old) rhs
    }
    ensures {
        Valued w.old w.new dest (Both_ lhs rhs) (inst_word (Inst.Div op s no_reg lhs rhs)) result
    }
{
    if let Some(by) = quotient_for(op) {
        if w.stage == Stage::Last && has_quotient(w, by, s, lhs, rhs) {
            by_rules(w, Dest::Fresh, by, s, lhs, rhs);
            return by_rules(w, dest, op, s, lhs, rhs);
        }
    }
    by_rules(w, dest, op, s, lhs, rhs)
}

fn by_rules(w: &mut Walk, dest: Dest, op: DivOp, s: Size, lhs: Operand, rhs: Operand) -> Operand
    requires {
        WalkOk w.old × Aimed (out_of w.old) dest × Live (out_of w.old) lhs × Live (out_of w.old) rhs
    }
    ensures {
        Valued w.old w.new dest (Both_ lhs rhs) (inst_word (Inst.Div op s no_reg lhs rhs)) result
    }
{
    let a = read_at(w.out, &w.t.values, s, lhs);
    let b = read_at(w.out, &w.t.values, s, rhs);
    let width = word::width_of(s);
    let ka = known::low(width, w.t.values.known_of(a));
    let kb = known::low(width, w.t.values.known_of(b));
    let unsigned = op == DivOp::Div || op == DivOp::Rem;
    if unsigned && kb.is_exact() && kb.lo != 0 {
        // Only a power of two or a number's division goes before the last walk, which knows most of
        // the dividend.
        if w.stage == Stage::Early && !is_imm(a) && u64::count_ones(kb.lo) != 1 {
            return by_number(w, dest, op, s, a, b, known::div(op, s, ka, kb));
        }
        let whole = zext(w, Dest::Fresh, width, a);
        if op == DivOp::Div {
            return near::quotient(w, dest, whole, kb.lo);
        }
        return remainder(w, dest, whole, kb.lo);
    }
    if !unsigned
        && kb.is_exact()
        && kb.lo > 1
        && kb.lo <= word::mask(width) / 2
        && (w.stage == Stage::Last || u64::count_ones(kb.lo) == 1)
        && !waits_for_lanes(w, a)
    {
        if u64::count_ones(kb.lo) == 1 {
            return signed_by_power(w, dest, op, s, a, kb.lo);
        }
        return signed_by_constant(w, dest, op, s, a, kb.lo);
    }
    // A signed division by a number stays a line until the last walk, so that `vector` can read the
    // number there.
    if !unsigned && kb.is_exact() && kb.lo > 1 && kb.lo <= word::mask(width) / 2 {
        return by_number(w, dest, op, s, a, b, known::div(op, s, ka, kb));
    }
    if unsigned {
        if let Some(count) = shift_count(w.out, &w.t.values, s, b) {
            return by_shift(w, dest, op, s, a, b, count);
        }
    }
    // A division of a number, or by 0 or 1, stays one line.
    if w.stage == Stage::Last
        && kb.hi > 1
        && !is_imm(a)
        && !retries::is_rare(w, a)
        && is_steady(w.analyses, w.f, &w.t.values, w.roles, w.block, b)
    {
        if unsigned {
            return by_reciprocal(w, dest, op, s, a, b);
        }
        return signed_by_reciprocal(w, dest, op, s, a, b);
    }
    let is_narrow = unsigned && ka.fits(Width::W32) && kb.fits(Width::W32);
    let s = if is_narrow { Size::S32 } else { s };
    numbered(w, dest, op, s, a, b, known::div(op, s, ka, kb))
}

/// The division of a short number waits for the last walk, since `vector` makes it in short lanes.
fn waits_for_lanes(w: &Walk, a: Operand) -> bool
    requires { WalkOk w.now × Live (out_of w.now) a }
{
    let is_short = match def(w.out, &w.t.values, a) {
        Inst::Sext { from, .. } => word::bits(from) <= 16,
        _ => false,
    };
    w.stage == Stage::Early && is_short
}

/// Whether the operand is a number, or is written in fewer loops than this block lies in. `hoist`
/// can move its remainder out only as products.
fn is_from_above(loops: &Loops, v: &Values, a: Operand, block: Label) -> bool
    requires { ValuesOk v.now × InTable a × (block.id < BLOCKS) }
{
    let Operand::Reg { reg } = a else {
        return true;
    };
    let home = v.home[reg.id as usize];
    loops.depth[home.id as usize % BLOCKS] < loops.depth[block.id as usize]
}

/// Whether the divisor was taken off the dividend, perhaps by a select, as in `of_step`. The last
/// walk leaves such a remainder.
fn is_near(out: &Func, v: &Values, a: Operand, by: Operand) -> bool
    requires { Readable_ out.now v.now × Live out.now a }
{
    match def(out, v, a) {
        Inst::Select {
            test: Test::Int { lhs, rhs, .. },
            ..
        } => same(lhs, by) || same(rhs, by),
        Inst::Bin {
            op: BinOp::Sub,
            rhs,
            ..
        } => same(rhs, by),
        _ => false,
    }
}

/// Whether the operand looks like a hash or a product, which is seldom below a divisor.
fn is_mixed(out: &Func, v: &Values, a: Operand) -> bool
    requires { Readable_ out.now v.now × Live out.now a }
{
    match def(out, v, a) {
        Inst::Bin { op, .. } => op != BinOp::Add && op != BinOp::Sub,
        Inst::Un { .. } => true,
        _ => false,
    }
}

/// Whether the dividend is a sum that is likely below twice the divisor, as a step round a ring.
fn is_step(out: &Func, v: &Values, s: Size, a: Operand, by: Operand) -> bool
    requires { Readable_ out.now v.now × Live out.now a × Live out.now by }
{
    let Inst::Bin { op, lhs, rhs, .. } = def(out, v, a) else {
        return false;
    };
    if let Some(_) = shift_count(out, v, s, by) {
        return false;
    }
    op == BinOp::Add && !is_mixed(out, v, lhs) && !is_mixed(out, v, rhs)
}

/// The remainder as an instruction.
fn rest(w: &mut Walk, dest: Dest, s: Size, a: Operand, by: Operand) -> Operand
    requires {
        WalkOk w.old × Aimed (out_of w.old) dest × Live (out_of w.old) a × Live (out_of w.old) by
    }
    ensures {
        Valued w.old w.new dest (Both_ a by) (inst_word (Inst.Div DivOp.Rem s no_reg a by)) result
    }
{
    let width = word::width_of(s);
    let ka = known::low(width, w.t.values.known_of(a));
    let kb = known::low(width, w.t.values.known_of(by));
    let k = known::div(DivOp::Rem, s, ka, kb);
    numbered(w, dest, DivOp::Rem, s, a, by, k)
}

/// Takes the divisor off once, if the dividend is at least the divisor. `expand` then tests whether
/// that was enough, and divides only where it was not.
fn of_step(w: &mut Walk, dest: Dest, s: Size, a: Operand, by: Operand) -> Operand
    requires {
        WalkOk w.old × Aimed (out_of w.old) dest × Live (out_of w.old) a × Live (out_of w.old) by
    }
    ensures {
        Valued w.old w.new dest (Both_ a by) (inst_word (Inst.Div DivOp.Rem s no_reg a by)) result
    }
{
    let less = plain(w, Dest::Fresh, BinOp::Sub, s, a, by);
    let over = Test::Int {
        cond: Cond::Uge,
        w: word::width_of(s),
        lhs: a,
        rhs: by,
    };
    let near = picked(w, Dest::Fresh, over, less, a);
    rest(w, dest, s, near, by)
}

/// The unsigned operation, where neither side may be negative.
fn without_sign(op: DivOp, width: Width, a: Known, b: Known) -> DivOp
    requires { Ordered (k_of a) × Ordered (k_of b) }
    ensures { DividesAs op result width a b }
{
    if !known::is_not_negative(width, a) || !known::is_not_negative(width, b) {
        return op;
    }
    match op {
        DivOp::SignedDiv => DivOp::Div,
        DivOp::SignedRem => DivOp::Rem,
        DivOp::Div | DivOp::Rem => op,
    }
}

/// The count `c` where `operand` was written as 1 << c at the size.
fn shift_count(out: &Func, v: &Values, s: Size, operand: Operand) -> Option<Operand>
    requires { Readable_ out.now v.now × Live out.now operand }
    ensures { ShiftCount out.now v.now s operand result }
{
    match def(out, v, operand) {
        Inst::Bin {
            op,
            s: found,
            lhs,
            rhs,
            ..
        } if op == BinOp::Shl && found == s && same(lhs, imm(1)) => Some(resolved(out, v, rhs)),
        _ => None,
    }
}

/// A divisor of 1 << c is a shift, or a mask of its bits below that one.
fn by_shift(
    w: &mut Walk,
    dest: Dest,
    op: DivOp,
    s: Size,
    a: Operand,
    d: Operand,
    c: Operand,
) -> Operand
    requires {
        WalkOk w.old
        × Aimed (out_of w.old) dest
        × Live (out_of w.old) a
        × Live (out_of w.old) d
        × PlainOp op
        × OneBy (out_of w.old) (values_of w.old) s d c
    }
    ensures { Valued w.old w.new dest (Both_ a d) (inst_word (Inst.Div op s no_reg a d)) result }
{
    if op == DivOp::Div {
        return bin(w, dest, BinOp::Shr, s, a, c);
    }
    let mask = bin(
        w,
        Dest::Fresh,
        BinOp::Add,
        s,
        d,
        imm(word::mask(word::width_of(s))),
    );
    bin(w, dest, BinOp::And, s, a, mask)
}

/// Whether `hoist` will move the divisor's reciprocal out of the loop that holds this block.
fn is_steady(a: &Analyses, f: &Func, v: &Values, roles: &Roles, at: Label, b: Operand) -> bool
    requires {
        Analyzed a.now f.now
        × Sized f.now
        × Placed a.now at
        × ValuesOk v.now
        × (length roles.now.of ≡ REGS)
        × HomeKnown a.now v.now b
    }
{
    let Operand::Reg { reg } = b else {
        return false;
    };
    let Within::Loop { head } = a.loops.innermost(at) else {
        return false;
    };
    if head.id == ENTRY.id {
        return false;
    }
    let above = a.dom.idom[head.id as usize];
    let Term::Jump { .. } = f.blocks[above.id as usize].term else {
        return false;
    };
    let home = v.home[reg.id as usize];
    !roles.is_phi(reg) && !a.loops.contains(&a.graph, head, home)
}

/// With m = (2^64 - 1) / d, the quotient is the high word of (a + 1) * m for `a` below 2^32, and
/// else that of a * m, or one more.
fn by_reciprocal(w: &mut Walk, dest: Dest, op: DivOp, s: Size, x: Operand, y: Operand) -> Operand
    requires {
        WalkOk w.old
        × Aimed (out_of w.old) dest
        × Live (out_of w.old) x
        × Live (out_of w.old) y
        × PlainOp op
    }
    ensures { Reciprocated w.old w.new dest op s x y result }
{
    let width = word::width_of(s);
    let a = zext(w, Dest::Fresh, width, x);
    let whole = zext(w, Dest::Fresh, width, y);
    let by = in_reg(w, Dest::Fresh, whole);
    let d = reg(by);
    let m = un(w, Dest::Fresh, UnOp::Reciprocal, Size::S64, by);
    if w.t.values.known_of(a).fits(Width::W32) {
        let next = wide(w, Dest::Fresh, BinOp::Add, a, imm(1));
        if op == DivOp::Div {
            return wide(w, dest, BinOp::MulHigh, next, m);
        }
        let q = wide(w, Dest::Fresh, BinOp::MulHigh, next, m);
        let most = wide(w, Dest::Fresh, BinOp::Mul, q, d);
        return wide(w, dest, BinOp::Sub, a, most);
    }
    let q = wide(w, Dest::Fresh, BinOp::MulHigh, a, m);
    let most = wide(w, Dest::Fresh, BinOp::Mul, q, d);
    let rest = wide(w, Dest::Fresh, BinOp::Sub, a, most);
    let over = Test::Int {
        cond: Cond::Uge,
        w: Width::W64,
        lhs: rest,
        rhs: d,
    };
    if op == DivOp::Div {
        let more = set(w, Dest::Fresh, over);
        return wide(w, dest, BinOp::Add, q, more);
    }
    let less = wide(w, Dest::Fresh, BinOp::Sub, rest, d);
    picked(w, dest, over, less, rest)
}

/// A select that stays, so that the register of `dest` is always written.
pub fn picked(w: &mut Walk, dest: Dest, test: Test, yes: Operand, no: Operand) -> Operand
    requires {
        WalkOk w.old
        × Aimed (out_of w.old) dest
        × LiveTest (out_of w.old) test
        × Live (out_of w.old) yes
        × Live (out_of w.old) no
    }
    ensures {
        Valued w.old w.new dest
          (Selecting test yes no)
          (inst_word (Inst.Select test no_reg yes no))
          result
    }
{
    let k = w.t.values.known_of(yes).join(w.t.values.known_of(no));
    let tested = test_held(w, test);
    let y = held(w, yes);
    let n = held(w, no);
    let dst = w.target(dest);
    let line = Inst::Select {
        test: tested,
        dst,
        yes: y,
        no: n,
    };
    w.define(line, dst, k)
}

/// Divides the magnitudes, and gives the result its sign.
fn signed_by_reciprocal(
    w: &mut Walk,
    dest: Dest,
    op: DivOp,
    s: Size,
    a: Operand,
    d: Operand,
) -> Operand
    requires {
        WalkOk w.old
        × Aimed (out_of w.old) dest
        × Live (out_of w.old) a
        × Live (out_of w.old) d
        × SignedOp op
    }
    ensures { Valued w.old w.new dest (Both_ a d) (inst_word (Inst.Div op s no_reg a d)) result }
{
    let top = word::bits(word::width_of(s)) as u64 - 1;
    let sign_a = bin(w, Dest::Fresh, BinOp::Sar, s, a, imm(top));
    let flipped_a = bin(w, Dest::Fresh, BinOp::Xor, s, a, sign_a);
    let size_a = bin(w, Dest::Fresh, BinOp::Sub, s, flipped_a, sign_a);
    let sign_d = bin(w, Dest::Fresh, BinOp::Sar, s, d, imm(top));
    let flipped_d = bin(w, Dest::Fresh, BinOp::Xor, s, d, sign_d);
    let size_d = bin(w, Dest::Fresh, BinOp::Sub, s, flipped_d, sign_d);
    if op == DivOp::SignedDiv {
        let part = by_reciprocal(w, Dest::Fresh, DivOp::Div, s, size_a, size_d);
        let sign = bin(w, Dest::Fresh, BinOp::Xor, s, sign_a, sign_d);
        return with_sign(w, dest, s, part, sign);
    }
    let part = by_reciprocal(w, Dest::Fresh, DivOp::Rem, s, size_a, size_d);
    with_sign(w, dest, s, part, sign_a)
}

/// The number if `sign` is 0, and its negative if `sign` is all ones.
fn with_sign(w: &mut Walk, dest: Dest, s: Size, part: Operand, sign: Operand) -> Operand
    requires {
        WalkOk w.old
        × Aimed (out_of w.old) dest
        × Live (out_of w.old) part
        × Live (out_of w.old) sign
    }
    ensures {
        Valued w.old w.new dest
          (Both_ part sign)
          (word_of (λ ρ.
            at s BinOp.Sub (at s BinOp.Xor (operand ρ part) (operand ρ sign)) (operand ρ sign)))
          result
    }
{
    let back = bin(w, Dest::Fresh, BinOp::Xor, s, part, sign);
    bin(w, dest, BinOp::Sub, s, back, sign)
}

/// A shift rounds down, so a negative dividend first gains `d - 1` to round towards zero.
fn signed_by_power(w: &mut Walk, dest: Dest, op: DivOp, s: Size, a: Operand, d: u64) -> Operand
    requires {
        WalkOk w.old
        × Aimed (out_of w.old) dest
        × Live (out_of w.old) a
        × (ones d ≡ 1)
        × (1 < d)
        × (2 * d < P s)
        × SignedOp op
    }
    ensures {
        Valued w.old w.new dest
          (Holding a)
          (inst_word (Inst.Div op s no_reg a (Operand.Imm d)))
          result
    }
{
    let top = word::bits(word::width_of(s)) as u64 - 1;
    let sign = bin(w, Dest::Fresh, BinOp::Sar, s, a, imm(top));
    let twos = u64::trailing_zeros(d) as u64;
    let ones = if twos == 1 { a } else { sign };
    let bias = bin(w, Dest::Fresh, BinOp::Shr, s, ones, imm(top + 1 - twos));
    let sum = bin(w, Dest::Fresh, BinOp::Add, s, a, bias);
    if op == DivOp::SignedDiv {
        return bin(w, dest, BinOp::Sar, s, sum, imm(twos));
    }
    let low = bin(w, Dest::Fresh, BinOp::And, s, sum, imm(d - 1));
    bin(w, dest, BinOp::Sub, s, low, bias)
}

/// With p = 32 + l and m = ceil(2^p / d), the floor of a * m / 2^p for a signed `a` of 32 bits,
/// where 2^l is the power of two below `d`. The product fits a word.
fn floored_half(w: &mut Walk, a: Operand, d: u64) -> Operand
    requires {
        WalkOk w.old × Live (out_of w.old) a × (2 * d < P Size.S32) × (2 < d) × ¬ (ones d ≡ 1)
    }
    ensures { Floored w.old w.new Size.S32 a d result }
{
    let p = 95 - u64::leading_zeros(d);
    let src = in_reg(w, Dest::Fresh, a);
    let whole = sext(w, Dest::Fresh, Width::W32, Size::S64, src);
    let m = held(w, imm((1u64 << p) / d + 1));
    let product = plain(w, Dest::Fresh, BinOp::Mul, Size::S64, whole, m);
    plain(
        w,
        Dest::Fresh,
        BinOp::Sar,
        Size::S64,
        product,
        imm(p as u64),
    )
}

/// The same at 64 bits, with p = 64 + l. The unsigned product of a negative `a` has m too many in
/// its high word.
fn floored_word(w: &mut Walk, a: Operand, d: u64) -> Operand
    requires {
        WalkOk w.old × Live (out_of w.old) a × (2 * d < P Size.S64) × (2 < d) × ¬ (ones d ≡ 1)
    }
    ensures { Floored w.old w.new Size.S64 a d result }
{
    let l = 63 - u64::leading_zeros(d);
    let m = imm(reciprocal_of(l, d).quotient + 1);
    let sign = wide(w, Dest::Fresh, BinOp::Sar, a, imm(63));
    let high = wide(w, Dest::Fresh, BinOp::MulHigh, a, m);
    let owed = wide(w, Dest::Fresh, BinOp::And, sign, m);
    let less = wide(w, Dest::Fresh, BinOp::Sub, high, owed);
    wide(w, Dest::Fresh, BinOp::Sar, less, imm(l as u64))
}

/// The floor is one below the quotient where the dividend is negative.
fn signed_by_constant(w: &mut Walk, dest: Dest, op: DivOp, s: Size, a: Operand, d: u64) -> Operand
    requires {
        WalkOk w.old
        × Aimed (out_of w.old) dest
        × Live (out_of w.old) a
        × (2 < d)
        × ¬ (ones d ≡ 1)
        × (2 * d < P s)
        × SignedOp op
    }
    ensures {
        Valued w.old w.new dest
          (Holding a)
          (inst_word (Inst.Div op s no_reg a (Operand.Imm d)))
          result
    }
{
    let top = word::bits(word::width_of(s)) as u64 - 1;
    let sign = bin(w, Dest::Fresh, BinOp::Sar, s, a, imm(top));
    let floor = match s {
        Size::S32 => floored_half(w, a, d),
        Size::S64 => floored_word(w, a, d),
    };
    if op == DivOp::SignedDiv {
        return bin(w, dest, BinOp::Sub, s, floor, sign);
    }
    let whole = bin(w, Dest::Fresh, BinOp::Sub, s, floor, sign);
    let taken = bin(w, Dest::Fresh, BinOp::Mul, s, whole, imm(d));
    bin(w, dest, BinOp::Sub, s, a, taken)
}

fn wide(w: &mut Walk, dest: Dest, op: BinOp, a: Operand, b: Operand) -> Operand
    requires {
        WalkOk w.old × Aimed (out_of w.old) dest × Live (out_of w.old) a × Live (out_of w.old) b
    }
    ensures { Valued w.old w.new dest (Both_ a b) (word_of (On Size.S64 op a b)) result }
{
    bin(w, dest, op, Size::S64, a, b)
}

fn by_quotient(w: &mut Walk, dest: Dest, a: Operand, d: u64) -> Operand
    requires {
        WalkOk w.old × Aimed (out_of w.old) dest × Live (out_of w.old) a × (0 < d) × (d < 2 ^ 64)
    }
    ensures {
        Valued w.old w.new dest (Holding a) (word_of (λ ρ. low Size.S64 (operand ρ a) % d)) result
    }
{
    let q = quotient(w, Dest::Fresh, a, d);
    let whole = wide(w, Dest::Fresh, BinOp::Mul, q, imm(d));
    wide(w, dest, BinOp::Sub, a, whole)
}

fn remainder(w: &mut Walk, dest: Dest, a: Operand, d: u64) -> Operand
    requires {
        WalkOk w.old × Aimed (out_of w.old) dest × Live (out_of w.old) a × (0 < d) × (d < 2 ^ 64)
    }
    ensures {
        Valued w.old w.new dest (Holding a) (word_of (λ ρ. low Size.S64 (operand ρ a) % d)) result
    }
{
    if u64::count_ones(d) == 1 {
        return wide(w, dest, BinOp::And, a, imm(d - 1));
    }
    let r = if near::is_below_twice(w, a, d) {
        near::remainder(w, dest, a, d)
    } else {
        by_quotient(w, dest, a, d)
    };
    w.narrow(r, known::range(0, d - 1));
    r
}

/// The quotient and remainder of 2^(64 + l) by d. The quotient fits because d is above 2^l.
#[derive(Drop)]
struct Reciprocal {
    quotient: u64,
    rest: u64,
}

fn reciprocal_of(l: u32, d: u64) -> Reciprocal
    requires { (l < 64) × (2 ^ l < d) }
    ensures { Quotient (64 + l) d result.quotient result.rest }
{
    let mut quotient: u64 = 0;
    let mut rest = 1u64 << l;
    for counter in 0..64 {
        let carry = rest >> 63 == 1;
        rest = rest << 1;
        quotient = quotient << 1;
        if carry || rest >= d {
            rest = word::sub(rest, d);
            quotient |= 1;
        }
    }
    Reciprocal { quotient, rest }
}

/// Granlund and Montgomery's division by a multiplication. With m = ceil(2^(64 + l) / d) and
/// e = m * d - 2^(64 + l), the quotient is a * m / 2^(64 + l) wherever a * e is below 2^(64 + l).
pub fn quotient(w: &mut Walk, dest: Dest, mut a: Operand, mut d: u64) -> Operand
    requires {
        WalkOk w.old × Aimed (out_of w.old) dest × Live (out_of w.old) a × (0 < d) × (d < 2 ^ 64)
    }
    ensures {
        Valued w.old w.new dest (Holding a) (word_of (λ ρ. low Size.S64 (operand ρ a) / d)) result
    }
{
    // An even divisor with no short multiplier tries again without its twos.
    let log = 'odd: loop {
        if u64::count_ones(d) == 1 {
            return wide(w, dest, BinOp::Shr, a, imm(u64::trailing_zeros(d) as u64));
        }
        let most = w.t.values.known_of(a).hi;
        let log = 63 - u64::leading_zeros(d);
        let mut l = 0;
        while l <= log {
            let r = reciprocal_of(l, d);
            if word::mul_high(most, d - r.rest) < 1u64 << l && r.quotient != u64::MAX {
                let high = wide(w, Dest::Fresh, BinOp::MulHigh, a, imm(r.quotient + 1));
                return wide(w, dest, BinOp::Shr, high, imm(l as u64));
            }
            l += 1;
        }
        if d % 2 != 0 {
            break log;
        }
        let twos = u64::trailing_zeros(d);
        a = wide(w, Dest::Fresh, BinOp::Shr, a, imm(twos as u64));
        d >>= twos;
    };
    let r = reciprocal_of(log, d);
    // Rounded down, the multiplier serves the dividend's successor, if that fits a word.
    if w.t.values.known_of(a).hi != u64::MAX && 0 < r.rest && r.rest <= 1u64 << log {
        let next = wide(w, Dest::Fresh, BinOp::Add, a, imm(1));
        let above = wide(w, Dest::Fresh, BinOp::MulHigh, next, imm(r.quotient));
        return wide(w, dest, BinOp::Shr, above, imm(log as u64));
    }
    // The multiplier has 65 bits, and `m` is its low 64. The last try failed, so twice the rest is
    // below `d`, and the next quotient is this one doubled.
    let m = word::add(r.quotient << 1, 1);
    let high = wide(w, Dest::Fresh, BinOp::MulHigh, a, imm(m));
    let gap = wide(w, Dest::Fresh, BinOp::Sub, a, high);
    let half = wide(w, Dest::Fresh, BinOp::Shr, gap, imm(1));
    let sum = wide(w, Dest::Fresh, BinOp::Add, half, high);
    wide(w, dest, BinOp::Shr, sum, imm(log as u64))
}
