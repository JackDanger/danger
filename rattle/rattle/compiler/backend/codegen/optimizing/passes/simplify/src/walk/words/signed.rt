// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Signed words: the upper half of a product as one line, the test that a product fits, and
//! magnitudes.

ghost { from Rattle.machine.types use Size, Width };
ghost { from Rattle.mid.specs.TheConstants use BLOCKS };
ghost { from Rattle.mid.types use BinOp, Inst, Operand, Test-Type as Test };
ghost {
  from Rattle.simplify.specs.Rules.Signed use
    AddedFactors, AsksHalves, Clear, Extends, Factors, Halves, IsMadeBy, Owed, PastComplement,
    Rounded, SignOf, ZeroAlike
};
ghost { from Rattle.simplify.specs.Rules.Ways use IsEquality };
ghost { from Rattle.simplify.specs.Walk.Conditions use KeptTest, LiveTest, Selecting };
ghost {
  from Rattle.simplify.specs.Walk.Told use
    Aimed, Both as Both_, Live, Readable as Readable_, Valued, WalkOk, inst_word, out_of, values_of,
    word_of
};
ghost { from Rattle.simplify.types use walk-state-Dest as Dest };
ghost { from Rattle.walk_rules.specs.Lemmas.Arms.Kit use On };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::walk::arith;
use crate::walk::arith::selects;
use crate::walk::deciding::ways::is_equality;
use crate::walk::state::{Dest, Stage, Walk};
use crate::walk::tables::value_table::{Expr, Key};
use crate::walk::tables::values::{Values, def, resolved};
use crate::walk::words::products::{Pair, operands};
use ids::Label;
use machine::{Size, Width};
use mid::{BinOp, Cond, Func, Inst, Operand, Reg, Term, Test, UnOp};
use mid_func::operand::{imm, reg, same};
use support::word;

const TOP: u64 = 1 << 63;

fn is_sign_of(out: &Func, v: &Values, sign: Operand, x: Operand) -> bool
    requires { Readable_ out.now v.now × Live out.now sign }
    ensures { T result → SignOf out.now v.now sign x }
{
    match operands(out, v, BinOp::Sar, sign) {
        Pair::Of { x: of, y: by } => same(of, x) && same(by, imm(63)),
        Pair::None => false,
    }
}

/// Whether `owed` is `y` where `x` is negative, and else 0.
fn is_owed(out: &Func, v: &Values, owed: Operand, x: Operand, y: Operand) -> bool
    requires { Readable_ out.now v.now × Live out.now owed × Live out.now x }
    ensures { T result → Owed out.now v.now owed x y }
{
    if v.known_of(x).lo >= TOP {
        return same(owed, y);
    }
    let Pair::Of { x: p, y: q } = operands(out, v, BinOp::And, owed) else {
        return false;
    };
    if same(q, y) {
        return is_sign_of(out, v, p, x);
    }
    same(p, y) && is_sign_of(out, v, q, x)
}

fn is_clear(out: &Func, v: &Values, x: Operand) -> bool
    requires { Readable_ out.now v.now × Live out.now x }
    ensures { T result → Clear out.now v.now x }
{
    v.known_of(x).hi < TOP
}

/// The words of whose signed product `a - b` is the upper half. The unsigned upper half has the
/// other factor too much for each factor that is negative.
fn factors(out: &Func, v: &Values, a: Operand, b: Operand) -> Pair
    requires { Readable_ out.now v.now × Live out.now a × Live out.now b }
    ensures { Factors out.now v.now a b result }
{
    if let Pair::Of { x, y } = operands(out, v, BinOp::MulHigh, a) {
        if is_owed(out, v, b, x, y) && is_clear(out, v, y) {
            return Pair::Of { x, y };
        }
        if is_owed(out, v, b, y, x) && is_clear(out, v, x) {
            return Pair::Of { x, y };
        }
        return Pair::None;
    }
    let Pair::Of { x: high, y: first } = operands(out, v, BinOp::Sub, a) else {
        return Pair::None;
    };
    let Pair::Of { x, y } = operands(out, v, BinOp::MulHigh, high) else {
        return Pair::None;
    };
    if is_owed(out, v, first, x, y) && is_owed(out, v, b, y, x) {
        return Pair::Of { x, y };
    }
    if is_owed(out, v, first, y, x) && is_owed(out, v, b, x, y) {
        return Pair::Of { x, y };
    }
    Pair::None
}

/// A difference of whole words, which may be the upper half of a signed product.
pub fn difference(w: &mut Walk, dest: Dest, a: Operand, b: Operand) -> Operand
    requires {
        WalkOk w.old × Aimed (out_of w.old) dest × Live (out_of w.old) a × Live (out_of w.old) b
    }
    ensures { Valued w.old w.new dest (Both_ a b) (word_of (On Size.S64 BinOp.Sub a b)) result }
{
    if let Pair::Of { x, y } = factors(w.out, &w.t.values, a, b) {
        return arith::plain(w, dest, BinOp::MulHighSigned, Size::S64, x, y);
    }
    arith::plain(w, dest, BinOp::Sub, Size::S64, a, b)
}

/// The words of whose signed product `a + b` is the upper half, where `b` is `0 - p - q`, as a
/// product of two extended words has it.
fn added_factors(out: &Func, v: &Values, a: Operand, b: Operand) -> Pair
    requires { Readable_ out.now v.now × Live out.now a × Live out.now b }
    ensures { AddedFactors out.now v.now a b result }
{
    let Pair::Of { x, y } = operands(out, v, BinOp::MulHigh, a) else {
        return Pair::None;
    };
    let Pair::Of { x: less, y: q } = operands(out, v, BinOp::Sub, b) else {
        return Pair::None;
    };
    let Pair::Of { x: zero, y: p } = operands(out, v, BinOp::Sub, less) else {
        return Pair::None;
    };
    if !same(zero, imm(0)) {
        return Pair::None;
    }
    if is_owed(out, v, p, x, y) && is_owed(out, v, q, y, x) {
        return Pair::Of { x, y };
    }
    if is_owed(out, v, p, y, x) && is_owed(out, v, q, x, y) {
        return Pair::Of { x, y };
    }
    Pair::None
}

/// A sum of whole words, which may be the upper half of a signed product.
pub fn sum(w: &mut Walk, dest: Dest, a: Operand, b: Operand) -> Operand
    requires {
        WalkOk w.old × Aimed (out_of w.old) dest × Live (out_of w.old) a × Live (out_of w.old) b
    }
    ensures { Valued w.old w.new dest (Both_ a b) (word_of (On Size.S64 BinOp.Add a b)) result }
{
    if let Pair::Of { x, y } = added_factors(w.out, &w.t.values, a, b) {
        return arith::plain(w, dest, BinOp::MulHighSigned, Size::S64, x, y);
    }
    if let Pair::Of { x, y } = added_factors(w.out, &w.t.values, b, a) {
        return arith::plain(w, dest, BinOp::MulHighSigned, Size::S64, x, y);
    }
    arith::sum(w, dest, a, b)
}

/// How many of a block's last rows are searched.
const MAX_ROWS: u32 = 16;

/// Whether the line extends a sign for the block's test that an exact result fits.
fn extends_tested(f: &Func, b: Label, line: Inst) -> bool
    requires { b.id < BLOCKS }
{
    let Inst::Sext {
        from: Width::W32,
        dst,
        ..
    } = line
    else {
        return false;
    };
    let term = f.blocks[b.id as usize].term;
    let Term::Branch { test, .. } = term else {
        return false;
    };
    match test {
        Test::Int { cond, lhs, .. } => is_equality(cond) && same(lhs, reg(dst)),
        Test::Float { .. } => false,
    }
}

/// The left operand of the last line near the block's end that is `op` by the number, and that
/// writes `dst` or reads `lhs`.
fn by_number(w: &Walk, op: BinOp, n: u64, dst: Operand, lhs: Operand) -> Option<Operand>
    requires { WalkOk w.now }
{
    let rows = w.f.blocks[w.block.id as usize].insts;
    let last = rows.len.saturating_sub(MAX_ROWS);
    let mut left = rows.len;
    while left > last {
        left -= 1;
        let row = rows.first as usize + left as usize;
        if row < mid::INSTS {
            if let Inst::Bin {
                op: found,
                dst: to,
                lhs: a,
                rhs,
                ..
            } = w.f.insts[row]
            {
                if found == op && same(rhs, imm(n)) && (same(reg(to), dst) || same(a, lhs)) {
                    return Some(a);
                }
            }
        }
    }
    None
}

/// Whether the block takes the signed upper half of the product too. The lower half then stays a
/// product, since one instruction says whether it fits. A shift is faster, and selection reads it.
pub fn has_upper_half(w: &Walk, dest: Dest, n: u64) -> bool
    requires { WalkOk w.now }
{
    let Dest::Reg { reg: dst } = dest else {
        return false;
    };
    if u64::count_ones(n) == 1 {
        return false;
    }
    match by_number(w, BinOp::Mul, n, reg(dst), imm(n)) {
        Some(lhs) => by_number(w, BinOp::MulHighSigned, n, imm(n), lhs).is_some(),
        None => false,
    }
}

/// Whether a product by the number is to stay one line, since the instruction says that it fits.
pub fn stays_whole(w: &Walk, s: Size, a: Operand, n: u64) -> bool
    requires { WalkOk w.now }
{
    if w.stage == Stage::Early {
        return false;
    }
    let key = Key::Pure {
        expr: Expr::Bin {
            op: BinOp::Mul,
            s,
            lhs: a,
            rhs: imm(n),
        },
    };
    if let Some(_) = w.t.table.find(&w.analyses.dom, &key, w.block) {
        return true;
    }
    let rows = w.f.blocks[w.block.id as usize].insts;
    let last = rows.len.saturating_sub(MAX_ROWS);
    let mut left = rows.len;
    while left > last {
        left -= 1;
        let row = rows.first as usize + left as usize;
        if row < mid::INSTS && extends_tested(w.f, w.block, w.f.insts[row]) {
            return true;
        }
    }
    false
}

/// The word that is 0 just where `x` is: a word and its sign are both 0 where the word is.
fn without_sign(out: &Func, v: &Values, x: Operand) -> Operand
    requires { Readable_ out.now v.now × Live out.now x }
    ensures { ZeroAlike out.now v.now x result }
{
    let Pair::Of { x: p, y: q } = operands(out, v, BinOp::Or, x) else {
        return x;
    };
    if is_sign_of(out, v, q, p) {
        return p;
    }
    if is_sign_of(out, v, p, q) { q } else { x }
}

/// The high and the low word of a number of 128 bits, where `x` is its high word once 2^63 is
/// added.
fn rounded(out: &Func, v: &Values, x: Operand) -> Pair
    requires { Readable_ out.now v.now × Live out.now x }
    ensures { Rounded out.now v.now x result }
{
    let Pair::Of { x: next, y: flag } = operands(out, v, BinOp::Sub, x) else {
        return Pair::None;
    };
    let Pair::Of { x: high, y: one } = operands(out, v, BinOp::Add, next) else {
        return Pair::None;
    };
    let Inst::Set {
        test: Test::Int {
            cond: Cond::Ult,
            w: Width::W64,
            lhs: low,
            rhs,
        },
        ..
    } = def(out, v, flag)
    else {
        return Pair::None;
    };
    if same(one, imm(1)) && same(resolved(out, v, rhs), imm(TOP)) {
        Pair::Of { x: high, y: low }
    } else {
        Pair::None
    }
}

/// Whether the operation `op` of `a` and `b`, in this order, wrote `x`.
pub fn is_made_by(
    out: &Func,
    v: &Values,
    x: Operand,
    op: BinOp,
    s: Size,
    a: Operand,
    b: Operand,
) -> bool
    requires { Readable_ out.now v.now × Live out.now x }
    ensures { T result → IsMadeBy out.now v.now x op s a b }
{
    match def(out, v, x) {
        Inst::Bin {
            op: found,
            s: size,
            lhs,
            rhs,
            ..
        } if found == op && size == s => same(lhs, a) && same(rhs, b),
        _ => false,
    }
}

/// The operand of 32 bits whose sign `x` extends.
pub fn extends(out: &Func, v: &Values, x: Operand) -> Option<Operand>
    requires { Readable_ out.now v.now × Live out.now x }
    ensures { Extends out.now v.now x result }
{
    if let Operand::Imm { bits } = x {
        if bits < 0x8000_0000 {
            return Some(x);
        }
        if bits >= 0xFFFF_FFFF_8000_0000 {
            return Some(imm(bits - 0xFFFF_FFFF_0000_0000));
        }
        return None;
    }
    match def(out, v, x) {
        Inst::Sext {
            from: Width::W32,
            to: Size::S64,
            src,
            ..
        } => Some(reg(src)),
        _ => None,
    }
}

/// The numbers of 32 bits, where `x` is the upper half of their product once 2^31 is added.
fn halves(out: &Func, v: &Values, x: Operand) -> Pair
    requires { Readable_ out.now v.now × Live out.now x }
    ensures { Halves out.now v.now x result }
{
    let Pair::Of { x: sum, y: by } = operands(out, v, BinOp::Sar, x) else {
        return Pair::None;
    };
    let Pair::Of { x: whole, y: half } = operands(out, v, BinOp::Add, sum) else {
        return Pair::None;
    };
    if !same(by, imm(32)) || !same(half, imm(0x8000_0000)) {
        return Pair::None;
    }
    let Pair::Of { x: p, y: q } = operands(out, v, BinOp::Mul, whole) else {
        return Pair::None;
    };
    let Some(a) = extends(out, v, p) else {
        return Pair::None;
    };
    let Some(b) = extends(out, v, q) else {
        return Pair::None;
    };
    Pair::Of { x: a, y: b }
}

/// The high word against the sign of the low one.
fn of_words(w: &mut Walk, cond: Cond, x: Operand) -> Test
    requires { WalkOk w.old × Live (out_of w.old) x × IsEquality cond }
    ensures { KeptTest w.old w.new (Test.Int cond Width.W64 x (Operand.Imm 0)) result }
{
    let test = Test::Int {
        cond,
        w: Width::W64,
        lhs: x,
        rhs: imm(0),
    };
    let bare = without_sign(w.out, &w.t.values, x);
    let Pair::Of { x: high, y: low } = rounded(w.out, &w.t.values, bare) else {
        return test;
    };
    let s = Size::S64;
    let sign = arith::plain(w, Dest::Fresh, BinOp::Sar, s, low, imm(63));
    if !is_made_by(w.out, &w.t.values, sign, BinOp::Sar, s, low, imm(63)) {
        return test;
    }
    Test::Int {
        cond,
        w: Width::W64,
        lhs: high,
        rhs: sign,
    }
}

fn are_halves(
    out: &Func,
    v: &Values,
    low: Operand,
    high: Operand,
    sign: Operand,
    a: Operand,
    b: Operand,
) -> bool
    requires { Readable_ out.now v.now × Live out.now low × Live out.now high × Live out.now sign }
    ensures {
        T result
        → IsMadeBy out.now v.now low BinOp.Mul Size.S32 a b
          × IsMadeBy out.now v.now high BinOp.MulHighSigned Size.S32 a b
          × IsMadeBy out.now v.now sign BinOp.Sar Size.S32 low (Operand.Imm 31)
    }
{
    let s = Size::S32;
    if !is_made_by(out, v, low, BinOp::Mul, s, a, b) {
        return false;
    }
    if !is_made_by(out, v, high, BinOp::MulHighSigned, s, a, b) {
        return false;
    }
    is_made_by(out, v, sign, BinOp::Sar, s, low, imm(31))
}

/// The same at 32 bits, which selection reads from the flags of the product.
pub fn of_halves(w: &mut Walk, test: Test, cond: Cond, a: Operand, b: Operand) -> Test
    requires {
        WalkOk w.old
        × LiveTest (out_of w.old) test
        × AsksHalves (out_of w.old) (values_of w.old) test cond a b
    }
    ensures { KeptTest w.old w.new test result }
{
    let s = Size::S32;
    let low = arith::plain(w, Dest::Fresh, BinOp::Mul, s, a, b);
    let high = arith::plain(w, Dest::Fresh, BinOp::MulHighSigned, s, a, b);
    let sign = arith::plain(w, Dest::Fresh, BinOp::Sar, s, low, imm(31));
    if are_halves(w.out, &w.t.values, low, high, sign, a, b) {
        return Test::Int {
            cond,
            w: Width::W32,
            lhs: high,
            rhs: sign,
        };
    }
    test
}

/// A test that a signed product fits its type, as a comparison of its upper half with the sign of
/// its lower half. At 32 bits it waits for the last walk, since `vector` takes the wide product.
pub fn of_product(w: &mut Walk, test: Test) -> Test
    requires { WalkOk w.old × LiveTest (out_of w.old) test }
    ensures { KeptTest w.old w.new test result }
{
    let Test::Int {
        cond,
        w: Width::W64,
        lhs,
        rhs: Operand::Imm { bits: 0 },
    } = test
    else {
        return test;
    };
    if !is_equality(cond) {
        return test;
    }
    if w.stage == Stage::Last {
        if let Pair::Of { x: a, y: b } = halves(w.out, &w.t.values, lhs) {
            return of_halves(w, test, cond, a, b);
        }
    }
    of_words(w, cond, lhs)
}

/// Whether `a` is the complement of `x` at the size, plus 1 at that size or on the whole word.
fn is_past_complement(out: &Func, v: &Values, s: Size, a: Operand, x: Operand) -> bool
    requires { Readable_ out.now v.now × Live out.now a }
    ensures { T result → PastComplement out.now v.now s a x }
{
    let Inst::Bin {
        op: BinOp::Add,
        s: outer,
        lhs,
        rhs: Operand::Imm { bits: 1 },
        ..
    } = def(out, v, a)
    else {
        return false;
    };
    let Inst::Un {
        op: UnOp::Not,
        s: inner,
        src,
        ..
    } = def(out, v, lhs)
    else {
        return false;
    };
    if inner != s || !same(reg(src), x) {
        return false;
    }
    if outer == s {
        return true;
    }
    outer == Size::S64
}

/// A magnitude takes `0 - x` where the source has `!x + 1`. It waits for the last walk, since
/// the ranges are read from the sum.
pub fn select(w: &mut Walk, dst: Reg, test: Test, yes: Operand, no: Operand) -> Operand
    requires {
        WalkOk w.old
        × (dst.id < (out_of w.old).nregs)
        × LiveTest (out_of w.old) test
        × Live (out_of w.old) yes
        × Live (out_of w.old) no
    }
    ensures {
        Valued w.old w.new
          (Dest.Reg dst)
          (Selecting test yes no)
          (inst_word (Inst.Select test dst yes no))
          result
    }
{
    if let Test::Int {
        cond: Cond::Slt,
        w: width,
        lhs: x,
        rhs: Operand::Imm { bits: 0 },
    } = test
    {
        let s = word::size_for(width);
        if w.stage == Stage::Last
            && word::width_of(s) == width
            && is_past_complement(w.out, &w.t.values, s, yes, x)
        {
            let negated = arith::plain(w, Dest::Fresh, BinOp::Sub, s, imm(0), x);
            return selects::select(w, dst, test, negated, no);
        }
    }
    selects::select(w, dst, test, yes, no)
}
