// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Two tests for equal, both wanted, or two for unequal, either wanted, are one test of twice the
//! bytes where each side is two neighbors in memory, or two numbers. Two such tests of words
//! against 0 are one test of their `Or`, and in the last walk any two are one test of the bits that
//! differ.

ghost { from Rattle.mid.types use Operand };
ghost {
  from Rattle.simplify.specs.Rules.Matching use
    Bitwise, Differs, Doubled, Either, Fit, FlagsOf, Halves, IsFlag, LivePair, LiveSides, Matched,
    PairHas, Paired, Regrouped, Says, Stacked, asked, wide
};
ghost {
  from Rattle.simplify.specs.Walk.Told use
    Aimed, Both as Both_, Live, Readable as Readable_, Valued, WalkOk, out_of, word_of
};
ghost { from Rattle.simplify.specs.Walk.Values use InTable, ValuesOk };
ghost { from Rattle.walk_rules.specs.Lemmas.Arms.Kit use On };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::walk::deciding::cheaper::is_local;
use crate::walk::deciding::conditions::simplest;
use crate::walk::deciding::flags;
use crate::walk::state::{Dest, Stage, Walk};
use crate::walk::tables::values::{Values, def};
use crate::walk::words::common;
use crate::walk::{arith, bytes, memory};
use machine::{Size, Width};
use mid::{BinOp, Cond, Func, Inst, Operand, Test};
use mid_func::operand::{imm, is_imm, same, same_start};
use support::word;

/// The two sides of a test.
#[derive(Clone, Copy)]
pub struct Sides {
    pub lhs: Operand,
    pub rhs: Operand,
}

/// Two tests whose four sides fit `half`. Those of `high` go above those of `low`, in a word of
/// size `s`.
#[derive(Clone, Copy)]
pub struct Pair {
    pub half: Width,
    pub s: Size,
    pub low: Sides,
    pub high: Sides,
}

/// An operation on flags.
#[derive(Clone, Copy)]
pub struct Chain {
    pub op: BinOp,
    pub s: Size,
}

/// Eight bytes are joined as pairs, fours and the whole.
const MAX_DEPTH: u32 = 3;

/// The test whose flags the operation joins.
fn cond_of(op: BinOp) -> Cond
    ensures { result ≡ asked op }
{
    if op == BinOp::Or { Cond::Ne } else { Cond::Eq }
}

fn fit(v: &Values, w: Width, x: Sides) -> bool
    requires { InTable x.lhs × InTable x.rhs }
    ensures { T result → Fit v.now w x }
{
    if !v.known_of(x.lhs).fits(w) {
        return false;
    }
    v.known_of(x.rhs).fits(w)
}

/// The sides of the test that the flag stands for.
fn sides_of(out: &Func, v: &Values, flag: Operand, op: BinOp) -> Option<Sides>
    requires { Readable_ out.now v.now × Live out.now flag }
    ensures { Says out.now v.now flag op result }
{
    if v.known_of(flag).hi > 1 {
        return None;
    }
    let asked = Test::Int {
        cond: Cond::Ne,
        w: Width::W64,
        lhs: flag,
        rhs: imm(0),
    };
    let s = simplest(out, v, asked);
    let Test::Int { cond, w, lhs, rhs } = s.test else {
        return None;
    };
    let x = Sides { lhs, rhs };
    if cond != cond_of(op) || !fit(v, w, x) {
        return None;
    }
    Some(x)
}

fn twice(half: Width) -> Option<Width>
    ensures { Doubled half result }
{
    match half {
        Width::W8 => Some(Width::W16),
        Width::W16 => Some(Width::W32),
        Width::W32 => Some(Width::W64),
        Width::W64 => None,
    }
}

/// Whether one load or one number could stand for the two. Nothing rests on the answer.
fn are_neighbors(w: &Walk, half: Width, whole: Width, low: Operand, high: Operand) -> bool
    requires { WalkOk w.now × Live (out_of w.now) low × Live (out_of w.now) high }
{
    if is_imm(low) && is_imm(high) {
        return true;
    }
    let Inst::Load { w: x, addr: a, .. } = def(w.out, &w.t.values, low) else {
        return false;
    };
    let Inst::Load { w: y, addr: b, .. } = def(w.out, &w.t.values, high) else {
        return false;
    };
    let nth = w.version.nth;
    x == half
        && y == half
        && same_start(a, b)
        && a.disp as i64 + word::bytes(half) as i64 == b.disp as i64
        && memory::is_current(&w.t.table, &w.analyses.dom, w.block, nth, low, half, a)
        && memory::is_current(&w.t.table, &w.analyses.dom, w.block, nth, high, half, b)
        && !memory::is_blocked(w, whole, a)
}

fn halves(w: &Walk, low: Sides, high: Sides) -> Option<Pair>
    requires { WalkOk w.now × LiveSides (out_of w.now) low × LiveSides (out_of w.now) high }
    ensures { Halves w.now low high result }
{
    let Inst::Load { w: half, .. } = def(w.out, &w.t.values, low.lhs) else {
        return None;
    };
    let whole = twice(half)?;
    if !are_neighbors(w, half, whole, low.lhs, high.lhs)
        || !are_neighbors(w, half, whole, low.rhs, high.rhs)
    {
        return None;
    }
    if !fit(&w.t.values, half, low) || !fit(&w.t.values, half, high) {
        return None;
    }
    Some(Pair {
        half,
        s: word::size_for(whole),
        low,
        high,
    })
}

/// The tests that `a` and `b` stand for, in the order of their bytes.
fn pair_of(w: &Walk, op: BinOp, a: Operand, b: Operand) -> Option<Pair>
    requires { WalkOk w.now × Live (out_of w.now) a × Live (out_of w.now) b × Bitwise op }
    ensures { Paired w.now op a b result }
{
    let x = sides_of(w.out, &w.t.values, a, op)?;
    let y = sides_of(w.out, &w.t.values, b, op)?;
    match halves(w, x, y) {
        Some(p) => Some(p),
        None => halves(w, y, x),
    }
}

/// `high` above `low`, which is one load or one number where the search was right.
fn stacked(w: &mut Walk, half: Width, s: Size, low: Operand, high: Operand) -> Operand
    requires { WalkOk w.old × Live (out_of w.old) low × Live (out_of w.old) high }
    ensures { Stacked w.old w.new half s low high result }
{
    let by = imm(word::bits(half) as u64);
    let above = arith::plain(w, Dest::Fresh, BinOp::Shl, s, high, by);
    match bytes::joined(w, Dest::Fresh, s, low, above) {
        Some(value) => value,
        None => arith::plain(w, Dest::Fresh, BinOp::Add, s, low, above),
    }
}

fn widened(w: &mut Walk, dest: Dest, op: BinOp, p: Pair) -> Operand
    requires { WalkOk w.old × Aimed (out_of w.old) dest × LivePair (out_of w.old) p }
    ensures { Valued w.old w.new dest (PairHas p) (word_of (wide op p)) result }
{
    let lhs = stacked(w, p.half, p.s, p.low.lhs, p.high.lhs);
    let rhs = stacked(w, p.half, p.s, p.low.rhs, p.high.rhs);
    let test = Test::Int {
        cond: cond_of(op),
        w: word::width_of(p.s),
        lhs,
        rhs,
    };
    arith::set(w, dest, test)
}

fn paired(w: &mut Walk, dest: Dest, c: Chain, a: Operand, b: Operand) -> Option<Operand>
    requires {
        WalkOk w.old
        × Aimed (out_of w.old) dest
        × Live (out_of w.old) a
        × Live (out_of w.old) b
        × Bitwise c.op
    }
    ensures { Matched w.old w.new dest c a b result }
{
    let p = pair_of(w, c.op, a, b)?;
    Some(widened(w, dest, c.op, p))
}

/// `a op b` as `rest op both`, where `a` is `rest op part`, and `part` and `b` make one flag.
fn beside(w: &mut Walk, c: Chain, a: Operand, b: Operand) -> Option<Sides>
    requires { WalkOk w.old × Live (out_of w.old) a × Live (out_of w.old) b × Bitwise c.op }
    ensures { Regrouped w.old w.new c a b result }
{
    let Inst::Bin {
        op,
        s,
        lhs,
        rhs,
        ..
    } = def(w.out, &w.t.values, a)
    else {
        return None;
    };
    if op != c.op || s != c.s {
        return None;
    }
    if let Some(both) = paired(w, Dest::Fresh, c, rhs, b) {
        return Some(Sides { lhs, rhs: both });
    }
    let both = paired(w, Dest::Fresh, c, lhs, b)?;
    Some(Sides {
        lhs: rhs,
        rhs: both,
    })
}

fn regrouped(w: &mut Walk, c: Chain, x: Sides) -> Option<Sides>
    requires { WalkOk w.old × LiveSides (out_of w.old) x × Bitwise c.op }
    ensures { Regrouped w.old w.new c x.lhs x.rhs result }
{
    match beside(w, c, x.lhs, x.rhs) {
        Some(next) => Some(next),
        None => beside(w, c, x.rhs, x.lhs),
    }
}

fn chained(w: &mut Walk, dest: Dest, c: Chain, a: Operand, b: Operand) -> Option<Operand>
    requires {
        WalkOk w.old
        × Aimed (out_of w.old) dest
        × Live (out_of w.old) a
        × Live (out_of w.old) b
        × Bitwise c.op
    }
    ensures { Matched w.old w.new dest c a b result }
{
    if let Some(value) = paired(w, dest, c, a, b) {
        return Some(value);
    }
    let mut x = Sides { lhs: a, rhs: b };
    for joins in 0..MAX_DEPTH {
        x = match regrouped(w, c, x) {
            Some(next) => next,
            None if joins == 0 => return None,
            None => break,
        };
        if let Some(value) = paired(w, dest, c, x.lhs, x.rhs) {
            return Some(value);
        }
    }
    Some(arith::plain(w, dest, c.op, c.s, x.lhs, x.rhs))
}

/// Whether the test is of a word against 0. Narrower numbers are left to the rules for spans.
fn tests_word(v: &Values, x: Sides) -> bool
    requires { ValuesOk v.now × InTable x.lhs }
    ensures { T result → x.rhs ≡ Operand.Imm 0 }
{
    same(x.rhs, imm(0)) && !v.known_of(x.lhs).fits(Width::W32)
}

/// Two words are 0 where their `Or` is. The flags are of this block.
fn of_zeros(w: &mut Walk, dest: Dest, c: Chain, a: Operand, b: Operand) -> Option<Operand>
    requires {
        WalkOk w.old
        × Aimed (out_of w.old) dest
        × Live (out_of w.old) a
        × Live (out_of w.old) b
        × Bitwise c.op
    }
    ensures { Matched w.old w.new dest c a b result }
{
    if !is_local(&w.t.values, w.block, a) || !is_local(&w.t.values, w.block, b) {
        return None;
    }
    let x = sides_of(w.out, &w.t.values, a, c.op)?;
    let y = sides_of(w.out, &w.t.values, b, c.op)?;
    if !tests_word(&w.t.values, x) || !tests_word(&w.t.values, y) {
        return None;
    }
    let either = arith::plain(w, Dest::Fresh, BinOp::Or, Size::S64, x.lhs, y.lhs);
    let test = Test::Int {
        cond: cond_of(c.op),
        w: Width::W64,
        lhs: either,
        rhs: imm(0),
    };
    Some(arith::set(w, dest, test))
}

/// The bits in which the sides differ.
fn difference(w: &mut Walk, x: Sides) -> Operand
    requires { WalkOk w.old × LiveSides (out_of w.old) x }
    ensures { Differs w.old w.new x result }
{
    if same(x.rhs, imm(0)) {
        return x.lhs;
    }
    arith::in_order(w, Dest::Fresh, BinOp::Xor, x.lhs, x.rhs)
}

/// The bits of either word.
fn either(w: &mut Walk, x: Operand, y: Operand) -> Operand
    requires { WalkOk w.old × Live (out_of w.old) x × Live (out_of w.old) y }
    ensures { Either w.old w.new x y result }
{
    match common::repeated(w, BinOp::Or, Size::S64, x, y) {
        Some(one) => one,
        None => arith::in_order(w, Dest::Fresh, BinOp::Or, x, y),
    }
}

/// Two pairs are equal where no bit of either differs. The flags are of this block. This waits for
/// the last walk, so that the steps on loops and spans still see them.
fn of_differences(w: &mut Walk, dest: Dest, c: Chain, a: Operand, b: Operand) -> Option<Operand>
    requires {
        WalkOk w.old
        × Aimed (out_of w.old) dest
        × Live (out_of w.old) a
        × Live (out_of w.old) b
        × Bitwise c.op
    }
    ensures { Matched w.old w.new dest c a b result }
{
    if w.stage == Stage::Early
        || !is_local(&w.t.values, w.block, a)
        || !is_local(&w.t.values, w.block, b)
    {
        return None;
    }
    let x = sides_of(w.out, &w.t.values, a, c.op)?;
    let y = sides_of(w.out, &w.t.values, b, c.op)?;
    let first = difference(w, x);
    let second = difference(w, y);
    let test = Test::Int {
        cond: cond_of(c.op),
        w: Width::W64,
        lhs: either(w, first, second),
        rhs: imm(0),
    };
    Some(arith::set(w, dest, test))
}

fn is_flag(v: &Values, x: Operand) -> bool
    requires { InTable x }
    ensures { T result → IsFlag v.now x }
{
    v.known_of(x).hi <= 1
}

/// The two flags that the operation joined to give `x`.
fn flags_of(w: &Walk, op: BinOp, x: Operand) -> Option<Sides>
    requires { WalkOk w.now × Live (out_of w.now) x × Bitwise op }
    ensures { FlagsOf w.now op x result }
{
    let Inst::Bin {
        op: own,
        lhs,
        rhs,
        ..
    } = def(w.out, &w.t.values, x)
    else {
        return None;
    };
    if own == op && is_flag(&w.t.values, lhs) && is_flag(&w.t.values, rhs) {
        Some(Sides { lhs, rhs })
    } else {
        None
    }
}

/// Whether a test of this block wrote the flag.
fn is_set_here(w: &Walk, x: Operand) -> bool
    requires { WalkOk w.now × Live (out_of w.now) x }
{
    match def(w.out, &w.t.values, x) {
        Inst::Set { .. } => is_local(&w.t.values, w.block, x),
        _ => false,
    }
}

/// A flag and a join of flags as one chain, `(a op x) op y`, which `cheaper` turns into one test
/// where a branch reads it. Whether one does is not asked. This waits for the last walk, as
/// `cheaper` does, so that the steps on loops and spans still see the flags.
fn chained_on(w: &mut Walk, dest: Dest, c: Chain, a: Operand, b: Operand) -> Option<Operand>
    requires {
        WalkOk w.old
        × Aimed (out_of w.old) dest
        × Live (out_of w.old) a
        × Live (out_of w.old) b
        × Bitwise c.op
    }
    ensures { Matched w.old w.new dest c a b result }
{
    if w.stage == Stage::Early
        || !is_local(&w.t.values, w.block, a)
        || !is_local(&w.t.values, w.block, b)
        || !is_flag(&w.t.values, a)
    {
        return None;
    }
    let parts = flags_of(w, c.op, b)?;
    if !is_set_here(w, parts.rhs) {
        return None;
    }
    let first = arith::plain(w, Dest::Fresh, c.op, c.s, a, parts.lhs);
    Some(arith::plain(w, dest, c.op, c.s, first, parts.rhs))
}

/// `a op b`, with one mask or one test for those that can be joined.
pub fn of_tests(w: &mut Walk, dest: Dest, op: BinOp, s: Size, a: Operand, b: Operand) -> Operand
    requires {
        WalkOk w.old × Aimed (out_of w.old) dest × Live (out_of w.old) a × Live (out_of w.old) b
    }
    ensures { Valued w.old w.new dest (Both_ a b) (word_of (On s op a b)) result }
{
    if op != BinOp::Or && op != BinOp::And {
        return flags::of_flags(w, dest, op, s, a, b);
    }
    if let Some(one) = common::repeated(w, op, s, a, b) {
        return arith::zext(w, dest, word::width_of(s), one);
    }
    if let Some(value) = common::or_of(w, dest, op, s, a, b) {
        return value;
    }
    let chain = Chain { op, s };
    if let Some(value) = of_zeros(w, dest, chain, a, b) {
        return value;
    }
    if let Some(value) = chained(w, dest, chain, a, b) {
        return value;
    }
    if let Some(value) = chained_on(w, dest, chain, a, b) {
        return value;
    }
    match of_differences(w, dest, chain, a, b) {
        Some(value) => value,
        None => flags::of_flags(w, dest, op, s, a, b),
    }
}
