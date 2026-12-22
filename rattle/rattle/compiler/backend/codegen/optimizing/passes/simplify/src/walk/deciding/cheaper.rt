// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Tests that other tests say in fewer instructions. Each rule proposes lines, and a check of what
//! wrote the values decides whether the new test stands.

ghost { from Rattle.machine.types use Size, Width };
ghost { from Rattle.mid.types use Operand, Test-Type as Test };
ghost { from Rattle.simplify.specs.Rules.Ways use FlagFor };
ghost { from Rattle.simplify.specs.Walk.Conditions use KeptTest, LiveTest };
ghost {
  from Rattle.simplify.specs.Walk.Conditions.Cheaper use
    BoundOf, Bounds, Complements, Divides, Emitting, Forces, Forcing, IsShort, Joins, Made, Quotient
};
ghost { from Rattle.simplify.specs.Walk.Reading use Commutes };
ghost {
  from Rattle.simplify.specs.Walk.Told use Live, Readable as Readable_, WalkOk, out_of, values_of
};
ghost { from Rattle.simplify.specs.Walk.Values use InTable, ValuesOk };
ghost { from Rattle.simplify_theory.specs.Uses use of_test };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::values::eval;
use crate::walk::arith;
use crate::walk::deciding::conditions::{simplest, unextended};
use crate::walk::deciding::{multiples, parts, picked, stops, ways};
use crate::walk::state::{Dest, Stage, Walk};
use crate::walk::tables::value_table::Key;
use crate::walk::tables::values::{Values, def, resolved};
use crate::walk::words::pairs::steps::kept_by_one_term;
use crate::walk::words::{exact, signed};
use ids::Label;
use machine::{Size, Width};
use mid::{BLOCKS, BinOp, Cond, DivOp, Func, INSTS, Inst, Operand, REGS, Term, Test, UnOp};
use mid_func::operand::{imm, is_imm, reg, same, same_pair};
use shallow::FixedStack;
use support::word;

/// An unsigned test of `a` against a bound: `a <= most`, or with `above` its opposite.
#[derive(Clone, Copy)]
struct Bounded {
    w: Width,
    a: Operand,
    most: Operand,
    above: bool,
}

fn bound_of(test: Test) -> Option<Bounded>
    ensures { BoundOf test result }
{
    let Test::Int { cond, w, lhs, rhs } = test else {
        return None;
    };
    let (a, most, above) = match cond {
        Cond::Ule => (lhs, rhs, false),
        Cond::Ugt => (lhs, rhs, true),
        Cond::Uge => (rhs, lhs, false),
        Cond::Ult => (rhs, lhs, true),
        _ => return None,
    };
    Some(Bounded { w, a, most, above })
}

/// Whether the operation `op` of `a` and `b`, in either order, wrote `x`.
pub fn is_made(
    out: &Func,
    v: &Values,
    x: Operand,
    op: BinOp,
    s: Size,
    a: Operand,
    b: Operand,
) -> bool
    requires { Readable_ out.now v.now × Live out.now x × Commutes op }
    ensures { T result → Made out.now v.now x op s a b }
{
    match def(out, v, x) {
        Inst::Bin {
            op: found,
            s: size,
            lhs,
            rhs,
            ..
        } if found == op && size == s => {
            same_pair(resolved(out, v, lhs), resolved(out, v, rhs), a, b)
        }
        _ => false,
    }
}

pub fn is_local(v: &Values, block: Label, x: Operand) -> bool
    requires { ValuesOk v.now × InTable x }
{
    match x {
        Operand::Reg { reg } => v.home[reg.id as usize].id == block.id,
        Operand::Imm { .. } => false,
    }
}

fn words(cond: Cond, lhs: Operand, rhs: Operand) -> Test
    ensures { result ≡ Test.Int cond Width.W64 lhs rhs }
{
    let w = Width::W64;
    Test::Int { cond, w, lhs, rhs }
}

/// `a <= n / by` holds just where the product of `a` and `by` is at most `n`. Where both fit 32
/// bits, the product fits a word.
fn by_product(w: &mut Walk, test: Test, b: Bounded, n: u64, by: Operand) -> Test
    requires {
        WalkOk w.old
        × LiveTest (out_of w.old) test
        × Bounds test b
        × Live (out_of w.old) by
        × ((s : Size) × Quotient w.old b.most n s by)
    }
    ensures { KeptTest w.old w.new test result }
{
    let v = &w.t.values;
    if !v.known_of(b.a).fits(b.w) || !v.known_of(by).fits(Width::W32) || n > word::mask(b.w) {
        return test;
    }
    if !v.known_of(b.a).fits(Width::W32) {
        return test;
    }
    let whole = arith::bin(w, Dest::Fresh, BinOp::Mul, Size::S64, b.a, by);
    if !is_made(w.out, &w.t.values, whole, BinOp::Mul, Size::S64, b.a, by) {
        return test;
    }
    words(if b.above { Cond::Ugt } else { Cond::Ule }, whole, imm(n))
}

/// `a <= u64::MAX / by` holds just where the upper half of the product is 0.
fn by_upper_half(w: &mut Walk, test: Test, b: Bounded, by: Operand) -> Test
    requires {
        WalkOk w.old
        × LiveTest (out_of w.old) test
        × Bounds test b
        × Live (out_of w.old) by
        × (b.w ≡ Width.W64)
        × Quotient w.old b.most 18446744073709551615 Size.S64 by
    }
    ensures { KeptTest w.old w.new test result }
{
    let high = arith::bin(w, Dest::Fresh, BinOp::MulHigh, Size::S64, b.a, by);
    if !is_made(w.out, &w.t.values, high, BinOp::MulHigh, Size::S64, b.a, by) {
        return test;
    }
    words(if b.above { Cond::Ne } else { Cond::Eq }, high, imm(0))
}

/// The other way round, where the product is by a number.
fn by_number(w: &Walk, test: Test) -> Test
    requires { WalkOk w.now × LiveTest (out_of w.now) test }
    ensures { KeptTest w.now w.now test result }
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
    let Inst::Bin {
        op: BinOp::MulHigh,
        s: Size::S64,
        lhs: a,
        rhs: Operand::Imm { bits: by },
        ..
    } = def(w.out, &w.t.values, lhs)
    else {
        return test;
    };
    match cond {
        Cond::Eq if by > 0 => words(Cond::Ule, a, imm(u64::MAX / by)),
        Cond::Ne if by > 0 => words(Cond::Ugt, a, imm(u64::MAX / by)),
        _ => test,
    }
}

/// A bound that a row of the table shows to be the quotient of a number. One from another block may
/// serve many tests.
fn under_quotient(w: &mut Walk, test: Test, b: Bounded, s: Size, of: Operand, by: Operand) -> Test
    requires {
        WalkOk w.old
        × LiveTest (out_of w.old) test
        × Bounds test b
        × Divides (out_of w.old) (values_of w.old) b.most s of by
    }
    ensures { KeptTest w.old w.new test result }
{
    let Operand::Imm { bits } = resolved(w.out, &w.t.values, of) else {
        return test;
    };
    let key = Key::Divided {
        op: DivOp::Div,
        s,
        lhs: of,
        rhs: by,
    };
    let Some(quotient) = w.t.table.find(&w.analyses.dom, &key, w.block) else {
        return test;
    };
    if !same(quotient, b.most) || is_imm(by) || !is_local(&w.t.values, w.block, b.most) {
        return test;
    }
    let n = word::low(word::width_of(s), bits);
    if n == u64::MAX && b.w == Width::W64 {
        by_upper_half(w, test, b, by)
    } else {
        by_product(w, test, b, n, by)
    }
}

fn is_short(w: Width) -> bool
    ensures { T result → IsShort w }
{
    match w {
        Width::W8 | Width::W16 => true,
        Width::W32 | Width::W64 => false,
    }
}

/// Of short numbers, the sum as a word is above the most that fits.
fn by_wide_sum(w: &mut Walk, test: Test, b: Bounded, _s: Size, other: Operand) -> Test
    requires {
        WalkOk w.old
        × LiveTest (out_of w.old) test
        × Bounds test b
        × Complements (out_of w.old) (values_of w.old) b.most _s other
        × Live (out_of w.old) other
    }
    ensures { KeptTest w.old w.new test result }
{
    if w.stage == Stage::Early || !is_local(&w.t.values, w.block, b.most) {
        return test;
    }
    if !is_short(b.w) {
        return test;
    }
    if !w.t.values.known_of(other).fits(b.w) {
        return test;
    }
    let asked = unextended(w.out, &w.t.values, b.w, b.a);
    let low = arith::zext(w, Dest::Fresh, b.w, b.a);
    let sum = arith::bin(w, Dest::Fresh, BinOp::Add, Size::S64, low, other);
    let found = unextended(w.out, &w.t.values, b.w, low);
    if !same(found, asked)
        || !w.t.values.known_of(low).fits(b.w)
        || !is_made(w.out, &w.t.values, sum, BinOp::Add, Size::S64, low, other)
    {
        return test;
    }
    let cond = if b.above { Cond::Ugt } else { Cond::Ule };
    words(cond, sum, imm(word::mask(b.w)))
}

/// `a` is above the complement of `other` just where their sum wraps, and so is below `a`. The
/// code that follows such a test often wants the sum. It waits for the last walk, since the ranges
/// are read from the test as it was written.
fn by_sum(w: &mut Walk, test: Test, b: Bounded, s: Size, other: Operand) -> Test
    requires {
        WalkOk w.old
        × LiveTest (out_of w.old) test
        × Bounds test b
        × Complements (out_of w.old) (values_of w.old) b.most s other
    }
    ensures { KeptTest w.old w.new test result }
{
    if w.stage == Stage::Early
        || word::width_of(s) != b.w
        || !is_local(&w.t.values, w.block, b.most)
    {
        return by_wide_sum(w, test, b, s, other);
    }
    let sum = arith::bin(w, Dest::Fresh, BinOp::Add, s, b.a, other);
    if !is_made(w.out, &w.t.values, sum, BinOp::Add, s, b.a, other) {
        return test;
    }
    Test::Int {
        cond: if b.above { Cond::Ult } else { Cond::Uge },
        w: b.w,
        lhs: sum,
        rhs: b.a,
    }
}

/// How many lines of an arm are read.
const MAX_AHEAD: u32 = 8;

/// Whether the arm soon adds 1 to the word.
fn steps(w: &Walk, arm: Label, word: Operand) -> bool {
    let insts = w.f.blocks[arm.id as usize % BLOCKS].insts;
    for row in insts.first..insts.first.saturating_add(insts.len.min(MAX_AHEAD)) {
        if let Inst::Bin {
            op: BinOp::Add,
            s: Size::S64,
            lhs: Operand::Reg { reg: from },
            rhs: Operand::Imm { bits: 1 },
            ..
        } = w.f.insts[row as usize % INSTS]
            && same(reg(w.t.values.names[from.id as usize % REGS]), word)
        {
            return true;
        }
    }
    false
}

fn wants_next(w: &Walk, word: Operand) -> bool {
    match w.f.blocks[w.block.id as usize % BLOCKS].term {
        Term::Branch { yes, no, .. } => steps(w, yes, word) || steps(w, no, word),
        _ => false,
    }
}

/// Whether the bound leaves room for one more in a word.
fn has_room(b: Bounded) -> bool
    ensures { T result → (b.w ≡ Width.W64) × (b.most ≡ Operand.Imm 18446744073709551614) }
{
    b.w == Width::W64 && same(b.most, imm(u64::MAX - 1))
}

/// A word is the greatest just where the next one wraps to 0, which the sum's own flags tell.
fn by_next(w: &mut Walk, test: Test, b: Bounded) -> Test
    requires { WalkOk w.old × LiveTest (out_of w.old) test × Bounds test b }
    ensures { KeptTest w.old w.new test result }
{
    if !has_room(b) || w.stage != Stage::Last || !wants_next(w, b.a) {
        return test;
    }
    let next = arith::bin(w, Dest::Fresh, BinOp::Add, Size::S64, b.a, imm(1));
    if !is_made(w.out, &w.t.values, next, BinOp::Add, Size::S64, b.a, imm(1)) {
        return test;
    }
    let cond = if b.above { Cond::Eq } else { Cond::Ne };
    words(cond, next, imm(0))
}

/// A test for overflow, with no division and no complement.
pub fn of_overflow(w: &mut Walk, test: Test) -> Test
    requires { WalkOk w.old × LiveTest (out_of w.old) test }
    ensures { KeptTest w.old w.new test result }
{
    let Some(b) = bound_of(test) else {
        return signed::of_product(w, test);
    };
    match def(w.out, &w.t.values, b.most) {
        Inst::Div {
            op: DivOp::Div,
            s,
            lhs,
            rhs,
            ..
        } => under_quotient(w, test, b, s, lhs, rhs),
        Inst::Un {
            op: UnOp::Not,
            s,
            src,
            ..
        } => by_sum(w, test, b, s, reg(src)),
        _ => by_next(w, test, b),
    }
}

/// How many flags are joined, one behind another.
const MAX_DEPTH: usize = 4;

/// Two flags, either wanted or both.
#[derive(Clone, Copy)]
struct Joined {
    either: bool,
    first: Operand,
    second: Operand,
}

fn join_of(out: &Func, v: &Values, flag: Operand) -> Option<Joined>
    requires { Readable_ out.now v.now × Live out.now flag }
    ensures { Joins out.now v.now flag result }
{
    match def(out, v, flag) {
        Inst::Bin { op, lhs, rhs, .. } if op == BinOp::Or || op == BinOp::And => Some(Joined {
            either: op == BinOp::Or,
            first: lhs,
            second: rhs,
        }),
        _ => None,
    }
}

/// Whether the test has this outcome with `x` on its left, whatever the registers hold.
fn forces(cond: Cond, w: Width, x: Operand, rhs: Operand, outcome: bool) -> bool
    ensures { T result → Forces cond w x rhs outcome }
{
    if same(x, rhs) {
        return eval::compare(cond, w, 0, 0) == outcome;
    }
    match (x, rhs) {
        (Operand::Imm { bits: a }, Operand::Imm { bits: b }) => {
            eval::compare(cond, w, a, b) == outcome
        }
        _ => false,
    }
}

/// A left side under which the test has this outcome.
fn forcing(cond: Cond, w: Width, rhs: Operand, outcome: bool) -> Option<Operand>
    ensures { Forcing cond w rhs outcome result }
{
    let tries = [imm(0), rhs, imm(1), imm(u64::MAX)];
    for k in 0..tries.len() {
        if forces(cond, w, tries[k], rhs, outcome) {
            return Some(tries[k]);
        }
    }
    None
}

/// The test `own`, made to give the outcome `either` where `other` has it too.
fn steered(w: &mut Walk, own: Test, other: Test, either: bool) -> Option<Test>
    requires { WalkOk w.old × LiveTest (out_of w.old) own × LiveTest (out_of w.old) other }
    ensures { Emitting w.old w.new (of_test other [] ++ of_test own []) result }
{
    let Test::Int {
        cond,
        w: width,
        lhs,
        rhs,
    } = own
    else {
        return None;
    };
    let forced = forcing(cond, width, rhs, either)?;
    let lhs = if either {
        picked::choose(w, other, forced, lhs)
    } else {
        picked::choose(w, other, lhs, forced)
    };
    Some(Test::Int {
        cond,
        w: width,
        lhs,
        rhs,
    })
}

/// Proposes one test for a flag of this block, which `says` checks.
fn propose(w: &mut Walk, flag: Operand) -> Option<Test>
    requires { WalkOk w.old × Live (out_of w.old) flag }
    ensures { Emitting w.old w.new (flag ∷ []) result }
{
    let mut joins = FixedStack::<(Test, bool), MAX_DEPTH>::new();
    let (mut first, mut depth) = (flag, MAX_DEPTH);
    let mut found = 'down: loop {
        if !is_local(&w.t.values, w.block, first) {
            return None;
        }
        if let Inst::Set { test, .. } = def(w.out, &w.t.values, first) {
            break test;
        }
        let j = join_of(w.out, &w.t.values, first)?;
        if depth == 0 || !is_local(&w.t.values, w.block, j.second) {
            return None;
        }
        let Inst::Set { test: own, .. } = def(w.out, &w.t.values, j.second) else {
            return None;
        };
        joins.push((own, j.either));
        first = j.first;
        depth -= 1;
    };
    'up: while let Some((own, either)) = joins.pop() {
        found = steered(w, own, found, either)?;
    }
    Some(found)
}

/// The check: whether `flag` is 1 where the test holds, and else 0.
pub fn says(out: &Func, v: &Values, flag: Operand, test: Test, depth: usize) -> bool
    requires { Readable_ out.now v.now × Live out.now flag × LiveTest out.now test }
    ensures { T result → FlagFor out.now v.now flag test }
{
    let (mut first, mut asked) = (flag, test);
    for counter in 0..depth {
        let Some(j) = join_of(out, v, first) else {
            break;
        };
        let Test::Int { cond, w, lhs, rhs } = asked else {
            return false;
        };
        let Inst::Select {
            test: other,
            yes,
            no,
            ..
        } = def(out, v, lhs)
        else {
            return false;
        };
        let (forced, kept) = if j.either { (yes, no) } else { (no, yes) };
        if !forces(cond, w, resolved(out, v, forced), rhs, j.either) {
            return false;
        }
        let lhs = kept;
        if !picked::is_set_by(out, v, j.second, Test::Int { cond, w, lhs, rhs }) {
            return false;
        }
        (first, asked) = (j.first, other);
    }
    picked::is_set_by(out, v, first, asked)
}

/// A test of flags that `|` and `&` join, as one test of a value that the other tests steer.
/// It waits for the last walk, so that the steps on loops and spans still see the flags.
fn of_flags(w: &mut Walk, test: Test) -> Test
    requires { WalkOk w.old × LiveTest (out_of w.old) test }
    ensures { KeptTest w.old w.new test result }
{
    let Test::Int { cond, lhs, rhs, .. } = test else {
        return test;
    };
    if w.stage == Stage::Early || !ways::is_equality(cond) || !same(rhs, imm(0)) {
        return test;
    }
    let Some(found) = propose(w, lhs) else {
        return test;
    };
    if !says(w.out, &w.t.values, lhs, found, MAX_DEPTH) {
        return test;
    }
    match found {
        Test::Int {
            cond: holds,
            w: width,
            lhs: a,
            rhs: b,
        } => Test::Int {
            cond: if cond == Cond::Ne {
                holds
            } else {
                eval::negated(holds)
            },
            w: width,
            lhs: a,
            rhs: b,
        },
        Test::Float { .. } => test,
    }
}

/// The test for a branch or a select.
pub fn cheaper(w: &mut Walk, test: Test) -> Test
    requires { WalkOk w.old × LiveTest (out_of w.old) test }
    ensures { KeptTest w.old w.new test result }
{
    let simple = simplest(w.out, &w.t.values, test);
    if simple.flipped {
        return test;
    }
    match bound_of(simple.test) {
        Some(_) => {
            let plain = of_overflow(w, simple.test);
            kept_by_one_term(w, plain)
        }
        None => {
            let short = exact::short::of_overflow(w, simple.test);
            let narrow = exact::of_overflow(w, short);
            let fits = signed::of_product(w, narrow);
            let low = parts::of_unsigned(w, fits);
            let near = parts::of_signed(w, low);
            let bounded = by_number(w, near);
            let ordered = stops::by_order(w, bounded);
            let divided = multiples::of_remainder(w, ordered);
            of_flags(w, divided)
        }
    }
}
