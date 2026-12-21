// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A test of an `Ordering` that `Select`s write, where `ways` finds no one test for it, as for a
//! pair of keys. The same `Select`s then choose among flags, and the `Ordering` need not be
//! computed.

mod apart;
pub mod bases;
mod blends;
mod guarded;
pub mod keyed;
pub mod keys;
pub mod nested;
pub mod numbers;
pub mod split;
pub mod sums;

ghost { from Rattle.machine.types use Width };
ghost { from Rattle.mid.types use Cond, Inst, Operand, Test-Type as Test };
ghost { from Rattle.simplify.specs.Rules.Proposing use proposing, select_levels };
ghost {
  from Rattle.simplify.specs.Rules.Ways use
    Answers, AsksAs, FlagFor, FlagOf, GivesOne, IsEquality, SetBy, WayIs
};
ghost { from Rattle.simplify.specs.Walk.Conditions use KeptTest, LiveTest, Selecting, TestHolding };
ghost { from Rattle.simplify.specs.Walk.Lookup use Emits };
ghost {
  from Rattle.simplify.specs.Walk.Told use
    Aimed, Live, Readable as Readable_, Valued, WalkOk, inst_word, no_reg, out_of
};
ghost { from Rattle.simplify.specs.Walk.Told.Blends use Blended, Taken };
ghost { from Rattle.simplify.specs.Walk.Told.Units use Picks };
ghost { from Rattle.simplify.types use walk-state-Dest as Dest };
ghost { from Rattle.simplify_theory.specs.Uses use of_test };
ghost { from Rattle.stack.specs.Machine use lifted };
ghost { from Rattle.walk_rules.specs.Lemmas.Tests use tests };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::values::known::Truth;
use crate::walk::arith::limbs;
use crate::walk::deciding::conditions::simplest;
use crate::walk::deciding::picked::guarded::Extreme;
use crate::walk::deciding::ways::{Selected, Way};
use crate::walk::deciding::{cheaper, flags, multiples, rungs, successors, tags, ways};
use crate::walk::lanes::Line;
use crate::walk::lanes::choosing::tops::any;
use crate::walk::state::{Dest, Stage, Walk, held, test_held};
use crate::walk::tables::value_table::Key;
use crate::walk::tables::values::{Values, class, def, resolved};
use crate::walk::words::{counters, signed};
use crate::walk::{arith, lanes};
use ids::Class;
use machine::{Float, Width};
use mid::{Cond, FloatCond, Func, Inst, LaneOp, Operand, Reg, Test};
use mid_func::lanes::has;
use mid_func::operand::{imm, reg, same, same_pair, same_test};
use shallow::{Descent, FixedStack, Nested};
use stack::Step;

/// Whether the low `w` bits of a value are `n`, or are not.
#[derive(Clone, Copy)]
struct Asked {
    cond: Cond,
    w: Width,
    n: u64,
}

/// How many selects a flag is picked through.
const MAX_DEPTH: u32 = 3;

const ROOM: usize = MAX_DEPTH as usize + 1;

fn answer(out: &Func, v: &Values, x: Operand, q: Asked) -> Way
    requires { Readable_ out.now v.now × Live out.now x × IsEquality q.cond }
    ensures { WayIs out.now v.now x (λ y. tests q.cond q.w y q.n) result }
{
    ways::passes(out, v, x, q.cond, q.w, q.n)
}

/// Whether each value that the selects pick has an answer.
fn has_answers(out: &Func, v: &Values, x: Operand, q: Asked) -> bool
    requires { Readable_ out.now v.now × Live out.now x × IsEquality q.cond }
{
    let mut values = Descent::<_, ROOM>::new(x, MAX_DEPTH);
    while let Some((y, depth)) = values.next() {
        let (Way::Unknown | Way::Floats { .. }) = answer(out, v, y, q) else {
            continue;
        };
        match def(out, v, y) {
            Inst::Select { yes, no, .. } if depth > 0 => values.enter_both(yes, no),
            _ => return false,
        }
    }
    true
}

/// A select of words as it stands, in a new register unless one holds it.
pub fn choose(w: &mut Walk, test: Test, yes: Operand, no: Operand) -> Operand
    requires {
        WalkOk w.old
        × LiveTest (out_of w.old) test
        × Live (out_of w.old) yes
        × Live (out_of w.old) no
    }
    ensures {
        Valued w.old w.new Dest.Fresh
          (Selecting test yes no)
          (inst_word (Inst.Select test no_reg yes no))
          result
    }
{
    let key = Key::Chosen { test, yes, no };
    if let Some(value) = w.t.table.find(&w.analyses.dom, &key, w.block) {
        return value;
    }
    let k = w.t.values.known_of(yes).join(w.t.values.known_of(no));
    let tested = test_held(w, test);
    let y = held(w, yes);
    let n = held(w, no);
    let dst = w.target(Dest::Fresh);
    let line = Inst::Select {
        test: tested,
        dst,
        yes: y,
        no: n,
    };
    let value = w.define(line, dst, k);
    w.remember(key, value);
    value
}

/// A value for whose answer a flag is wanted.
#[derive(Clone, Copy)]
struct Wanted {
    x: Operand,
    q: Asked,
    depth: u32,
}

/// A select that waits for the flag of one side.
#[derive(Clone, Copy)]
enum Waiting {
    ForYes { test: Test, no: Wanted },
    ForNo { test: Test, yes: Operand },
}

impl Nested<Wanted> for Walk<'_> {
    type Frame = Waiting;

    type Value = Operand;

    ghost contract = { lifted proposing };

    ghost levels = { select_levels };

    fn start(&mut self, task: Wanted) -> Step<Wanted, Waiting, Operand> {
        let Wanted { x, q, depth } = task;
        match answer(self.out, &self.t.values, x, q) {
            Way::Never => return Step::Done(imm(0)),
            Way::Always => return Step::Done(imm(1)),
            Way::When { test } => return Step::Done(arith::set(self, Dest::Fresh, test)),
            Way::Floats { .. } | Way::Unknown => {}
        }
        match def(self.out, &self.t.values, x) {
            Inst::Select { test, yes, no, .. } if depth > 0 => {
                let depth = depth - 1;
                let no = Wanted { x: no, q, depth };
                Step::Call(Wanted { x: yes, q, depth }, Waiting::ForYes { test, no })
            }
            _ => Step::Done(imm(0)),
        }
    }

    fn resume(&mut self, frame: Waiting, value: Operand) -> Step<Wanted, Waiting, Operand> {
        match frame {
            Waiting::ForYes { test, no } => Step::Call(no, Waiting::ForNo { test, yes: value }),
            Waiting::ForNo { test, yes } => Step::Done(choose(self, test, yes, value)),
        }
    }
}

/// Proposes the answer for `x` as a flag, which `answers` checks.
fn propose(w: &mut Walk, x: Operand, q: Asked) -> Operand
    requires { WalkOk w.old × Live (out_of w.old) x × IsEquality q.cond }
    ensures { Emits w.old w.new (x ∷ []) (result ∷ []) }
{
    let depth = MAX_DEPTH;
    shallow::run(w, Wanted { x, q, depth }, FixedStack::<_, ROOM>::new())
}

pub fn is_set_by(out: &Func, v: &Values, flag: Operand, test: Test) -> bool
    requires { Readable_ out.now v.now × Live out.now flag }
    ensures { T result → SetBy out.now v.now flag test }
{
    match def(out, v, flag) {
        Inst::Set { test: own, .. } => same_test(own, test),
        _ => false,
    }
}

/// The check: whether `flag` is 1 where the answer for `x` is yes, and else 0.
fn answers(out: &Func, v: &Values, flag: Operand, x: Operand, q: Asked) -> bool
    requires { Readable_ out.now v.now × Live out.now flag × Live out.now x × IsEquality q.cond }
    ensures { T result → Answers out.now v.now flag x q }
{
    let mut pairs = Descent::<_, ROOM>::new((flag, x), MAX_DEPTH);
    while let Some(((g, y), depth)) = pairs.next() {
        match answer(out, v, y, q) {
            Way::Never if same(resolved(out, v, g), imm(0)) => continue,
            Way::Always if same(resolved(out, v, g), imm(1)) => continue,
            Way::When { test } if is_set_by(out, v, g, test) => continue,
            Way::Floats { .. } | Way::Unknown => {}
            _ => return false,
        }
        let Inst::Select { test, yes, no, .. } = def(out, v, y) else {
            return false;
        };
        let Inst::Select {
            test: own,
            yes: a,
            no: b,
            ..
        } = def(out, v, g)
        else {
            return false;
        };
        if depth == 0 || !same_test(own, test) {
            return false;
        }
        pairs.enter_both((a, yes), (b, no));
    }
    true
}

/// What the test asks, and of which value, if it is a test for one number.
fn asked_by(out: &Func, v: &Values, test: Test) -> Option<(Operand, Asked)>
    requires { Readable_ out.now v.now × LiveTest out.now test }
    ensures { AsksAs out.now v.now test result }
{
    let Test::Int { cond, w, lhs, rhs } = simplest(out, v, test).test else {
        return None;
    };
    let Operand::Imm { bits } = rhs else {
        return None;
    };
    if !ways::is_equality(cond) {
        return None;
    }
    Some((lhs, Asked { cond, w, n: bits }))
}

fn is_flag_for(out: &Func, v: &Values, flag: Operand, test: Test) -> bool
    requires { Readable_ out.now v.now × Live out.now flag × LiveTest out.now test }
    ensures { T result → FlagFor out.now v.now flag test }
{
    match asked_by(out, v, test) {
        Some((x, q)) => answers(out, v, flag, x, q),
        None => false,
    }
}

/// The greatest number that an `Ordering` holds.
const MAX_ORDER: u64 = 2;

/// Whether `x` looks to be an `Ordering`, for which a flag can stand.
fn wants_flag(out: &Func, v: &Values, x: Operand, q: Asked) -> bool
    requires { Readable_ out.now v.now × Live out.now x × IsEquality q.cond }
{
    let (Way::Unknown | Way::Floats { .. }) = answer(out, v, x, q) else {
        return false;
    };
    v.known_of(x).hi == MAX_ORDER && has_answers(out, v, x, q)
}

/// The outcome of the test as a flag, if it asks of such an `Ordering`.
#[inline(always)]
fn flag_of(w: &mut Walk, test: Test) -> Option<Operand>
    requires { WalkOk w.old × LiveTest (out_of w.old) test }
    ensures { FlagOf w.old w.new test result }
{
    let Some((x, q)) = asked_by(w.out, &w.t.values, test) else {
        return None;
    };
    if !wants_flag(w.out, &w.t.values, x, q) {
        return None;
    }
    let flag = propose(w, x, q);
    if is_flag_for(w.out, &w.t.values, flag, test) {
        Some(flag)
    } else {
        None
    }
}

/// The same test, of a flag where there is one, and else in its cheapest form.
fn spread(w: &mut Walk, test: Test) -> Test
    requires { WalkOk w.old × LiveTest (out_of w.old) test }
    ensures { KeptTest w.old w.new test result }
{
    match flag_of(w, test) {
        Some(flag) => Test::Int {
            cond: Cond::Ne,
            w: Width::W32,
            lhs: flag,
            rhs: imm(0),
        },
        None => {
            let of_tag = tags::of_variant(w, test);
            cheaper::cheaper(w, of_tag)
        }
    }
}

/// The test, asked of masks where it reads a fold of their flags.
fn of_masks(w: &mut Walk, test: Test) -> Test
    requires { WalkOk w.old × LiveTest (out_of w.old) test }
    ensures { KeptTest w.old w.new test result }
{
    match any::asked(w, test) {
        Some(other) => other,
        None => test,
    }
}

/// The test that ends a block, which may be a rung of a ladder.
pub fn for_branch(w: &mut Walk, test: Test, is_rung: bool) -> Test
    requires { WalkOk w.old × LiveTest (out_of w.old) test }
    ensures { KeptTest w.old w.new test result }
{
    let left = split::left_of(w, test);
    let plain = spread(w, left);
    let masked = of_masks(w, plain);
    let counted = counters::test(w, masked);
    let asked = successors::lowered(w, counted);
    if !is_rung {
        return test_held(w, asked);
    }
    let whole = rungs::widened(w, asked);
    test_held(w, whole)
}

pub fn set(w: &mut Walk, dest: Dest, test: Test) -> Operand
    requires { WalkOk w.old × Aimed (out_of w.old) dest × LiveTest (out_of w.old) test }
    ensures { Valued w.old w.new dest (TestHolding test) (inst_word (Inst.Set test no_reg)) result }
{
    match limbs::tested(w, dest, test) {
        Some(value) => value,
        None => set_word(w, dest, test),
    }
}

fn set_word(w: &mut Walk, dest: Dest, test: Test) -> Operand
    requires { WalkOk w.old × Aimed (out_of w.old) dest × LiveTest (out_of w.old) test }
    ensures { Valued w.old w.new dest (TestHolding test) (inst_word (Inst.Set test no_reg)) result }
{
    match flag_of(w, test) {
        Some(flag) => flag,
        None => {
            // `Set` cannot state the opposite of an order of floats, so a select gives 0 or 1.
            let simple = simplest(w.out, &w.t.values, test);
            if simple.flipped {
                return choose(w, simple.test, imm(0), imm(1));
            }
            let of_tag = tags::of_variant(w, test);
            let plain = cheaper::of_overflow(w, of_tag);
            let divided = multiples::of_remainder(w, plain);
            let asked = of_masks(w, divided);
            arith::set(w, dest, asked)
        }
    }
}

/// The test under which the select gives 1, if it gives 0 elsewhere.
fn gives_one(out: &Func, v: &Values, test: Test, yes: Operand, no: Operand) -> Option<Test>
    requires { Readable_ out.now v.now × LiveTest out.now test × Live out.now yes × Live out.now no }
    ensures { GivesOne out.now v.now test yes no result }
{
    let a = resolved(out, v, yes);
    let b = resolved(out, v, no);
    if same(a, imm(1)) && same(b, imm(0)) {
        return Some(test);
    }
    if same(a, imm(0)) && same(b, imm(1)) {
        if let Way::When { test: other } = (Way::When { test }).not() {
            return Some(other);
        }
    }
    None
}

/// The one test of floats under which a select of two flags gives 1.
fn joins_floats(out: &Func, v: &Values, test: Test, yes: Operand, no: Operand) -> Option<Test>
    requires { Readable_ out.now v.now × LiveTest out.now test × Live out.now yes × Live out.now no }
    ensures { GivesOne out.now v.now test yes no result }
{
    if v.known_of(yes).hi > 1 || v.known_of(no).hi > 1 {
        return None;
    }
    let Way::When { test: one } = ways::gives_one(out, v, Selected { test, yes, no }) else {
        return None;
    };
    match one {
        Test::Float { .. } => Some(one),
        Test::Int { .. } => None,
    }
}

/// A select of words in a new register, or the flag of its test.
pub fn pick(w: &mut Walk, test: Test, yes: Operand, no: Operand) -> Operand
    requires {
        WalkOk w.old
        × LiveTest (out_of w.old) test
        × Live (out_of w.old) yes
        × Live (out_of w.old) no
    }
    ensures {
        Valued w.old w.new Dest.Fresh
          (Selecting test yes no)
          (inst_word (Inst.Select test no_reg yes no))
          result
    }
{
    match gives_one(w.out, &w.t.values, test, yes, no) {
        Some(one) => set(w, Dest::Fresh, one),
        None => choose(w, test, yes, no),
    }
}

fn select_simple(w: &mut Walk, test: Test, yes: Operand, no: Operand) -> Operand
    requires {
        WalkOk w.old
        × LiveTest (out_of w.old) test
        × Live (out_of w.old) yes
        × Live (out_of w.old) no
    }
    ensures { Emits w.old w.new (of_test test (yes ∷ no ∷ [])) (result ∷ []) }
{
    if let Some(one) = gives_one(w.out, &w.t.values, test, yes, no) {
        return set(w, Dest::Fresh, one);
    }
    let plain = spread(w, test);
    choose(w, plain, yes, no)
}

/// Proposes a select of words, with its test in the form that a branch on it takes.
pub fn select_new(w: &mut Walk, test: Test, yes: Operand, no: Operand) -> Operand
    requires {
        WalkOk w.old
        × LiveTest (out_of w.old) test
        × Live (out_of w.old) yes
        × Live (out_of w.old) no
    }
    ensures { Emits w.old w.new (of_test test (yes ∷ no ∷ [])) (result ∷ []) }
{
    let simple = simplest(w.out, &w.t.values, test);
    if simple.flipped {
        select_simple(w, simple.test, no, yes)
    } else {
        select_simple(w, simple.test, yes, no)
    }
}

/// The line on lanes, which the machine may lack, that picks the lesser or the greater of the two
/// floats that the test compares. Only the last walk asks, since `vector` takes no loop with such a
/// line.
pub fn compared(w: &Walk, dst: Reg, test: Test, yes: Operand, no: Operand) -> Option<Line>
    requires {
        WalkOk w.now
        × (dst.id < (out_of w.now).nregs)
        × Live (out_of w.now) yes
        × Live (out_of w.now) no
    }
    ensures { Picks w.now test yes no result }
{
    let Test::Float {
        cond: FloatCond::Lt,
        f,
        lhs,
        rhs,
    } = test
    else {
        return None;
    };
    if w.stage != Stage::Last || class(w.out, dst) != Class::Float {
        return None;
    }
    let width = match f {
        Float::F32 => Width::W32,
        Float::F64 => Width::W64,
    };
    let greater = same(yes, reg(rhs));
    let op = LaneOp::FloatChoose { greater };
    let fit = w.t.values.known_of(yes).fits(width) && w.t.values.known_of(no).fits(width);
    if fit && same_pair(yes, no, reg(lhs), reg(rhs)) {
        Some(Line {
            op,
            w: width,
            lhs: yes,
            rhs: no,
        })
    } else {
        None
    }
}

/// The vector register that a select of floats takes, where its test is decided.
fn decided_float(w: &Walk, dst: Reg, test: Test, yes: Operand, no: Operand) -> Option<Operand>
    requires {
        WalkOk w.now
        × (dst.id < (out_of w.now).nregs)
        × LiveTest (out_of w.now) test
        × Live (out_of w.now) yes
        × Live (out_of w.now) no
    }
    ensures { Taken w.now dst test yes no result }
{
    if class(w.out, dst) != Class::Float {
        return None;
    }
    let side = match split::decide(w, test) {
        Truth::Holds => yes,
        Truth::Fails => no,
        Truth::Unknown => return None,
    };
    match side {
        Operand::Reg { reg } if class(w.out, reg) == Class::Float => Some(side),
        _ => None,
    }
}

fn is_set(flag: Operand) -> Test
    ensures { result ≡ Test.Int Cond.Ne Width.W64 flag (Operand.Imm 0) }
{
    Test::Int {
        cond: Cond::Ne,
        w: Width::W64,
        lhs: flag,
        rhs: imm(0),
    }
}

/// The select of `part` or `kept` by their order.
fn ordered(w: &mut Walk, dst: Reg, found: Extreme, part: Operand, kept: Operand) -> Operand
    requires {
        WalkOk w.old
        × (dst.id < (out_of w.old).nregs)
        × Live (out_of w.old) part
        × Live (out_of w.old) kept
    }
    ensures {
        Valued w.old w.new
          (Dest.Reg dst)
          (Selecting (Test.Int found.order found.w part kept) part kept)
          (inst_word (Inst.Select (Test.Int found.order found.w part kept) dst part kept))
          result
    }
{
    let test = Test::Int {
        cond: found.order,
        w: found.w,
        lhs: part,
        rhs: kept,
    };
    within_sides(w, dst, test, part, kept)
}

/// The select of a carried value or of its extreme with an item.
fn of_guarded(w: &mut Walk, dst: Reg, test: Test, yes: Operand, no: Operand) -> Option<Operand>
    requires {
        WalkOk w.old
        × (dst.id < (out_of w.old).nregs)
        × LiveTest (out_of w.old) test
        × Live (out_of w.old) yes
        × Live (out_of w.old) no
    }
    ensures { Blended w.old w.new dst test yes no result }
{
    if let Some(found) = guarded::extreme(w, yes, no) {
        let none = guarded::idle(found.order, found.w)?;
        let part = pick(w, test, found.part, imm(none));
        return Some(ordered(w, dst, found, part, no));
    }
    let found = guarded::extreme(w, no, yes)?;
    let none = guarded::idle(found.order, found.w)?;
    let part = pick(w, test, imm(none), found.part);
    Some(ordered(w, dst, found, part, yes))
}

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
    if class(w.out, dst) == Class::Int {
        if let Some(one) = gives_one(w.out, &w.t.values, test, yes, no) {
            return set(w, Dest::Reg { reg: dst }, one);
        }
        if let Some(one) = joins_floats(w.out, &w.t.values, test, yes, no) {
            return set(w, Dest::Reg { reg: dst }, one);
        }
        if let Some(span) = flags::selected(w.out, &w.t.values, test, yes, no) {
            return flags::flag(w, Dest::Reg { reg: dst }, span);
        }
        if let Some(keys) = keys::ordered_by(w, test, yes, no) {
            return keys::below(w, Dest::Reg { reg: dst }, keys);
        }
        if let Some(tied) = keyed::tied(w, test, yes, no) {
            let apart = pick(w, test, yes, tied.other);
            return within_sides(w, dst, tied.equal, tied.tie, apart);
        }
        if let Some(keyed) = keyed::keyed(w, test, yes, no) {
            let flag = keyed::flag(w, keyed);
            return within_sides(w, dst, is_set(flag), keyed.a, keyed.b);
        }
    }
    if let Some(side) = decided_float(w, dst, test, yes, no) {
        return side;
    }
    match nested::shorter(w, test, yes, no) {
        Some(one) => within_sides(w, dst, one.test, one.yes, one.no),
        None => match of_two(w, dst, test, yes, no) {
            Some(value) => value,
            None => within_sides(w, dst, test, yes, no),
        },
    }
}

/// The machine's choice in a new register, which keeps the width that both sides fit.
fn chosen_apart(w: &mut Walk, line: Line) -> Operand
    requires { WalkOk w.old × Live (out_of w.old) line.lhs × Live (out_of w.old) line.rhs }
    ensures {
        WalkOk w.new
        × Live (out_of w.new) result
        × ((out_of w.old).nregs ≤ (out_of w.new).nregs)
        × ((t : Test) (a b : Operand)
            → Picks w.old t a b (Option.some line)
            → Valued w.old w.new Dest.Fresh
                (Selecting t a b)
                (inst_word (Inst.Select t no_reg a b))
                result)
    }
{
    let k = w.t.values.known_of(line.lhs);
    let both = k.join(w.t.values.known_of(line.rhs));
    let value = lanes::numbered(w, Dest::Fresh, line);
    w.narrow(value, both);
    value
}

/// A select on either of two tests, of which the first compares its sides, as in `max`: the
/// machine's choice, and then a select on the second test.
fn of_either(w: &mut Walk, dst: Reg, test: Test, yes: Operand, no: Operand) -> Option<Operand>
    requires {
        WalkOk w.old
        × (dst.id < (out_of w.old).nregs)
        × LiveTest (out_of w.old) test
        × Live (out_of w.old) yes
        × Live (out_of w.old) no
    }
    ensures { Blended w.old w.new dst test yes no result }
{
    let tests = split::either_of(w, test)?;
    let line = compared(w, dst, tests.first, yes, no)?;
    if !has(&w.t.lanes, line.op, line.w) {
        return None;
    }
    let chosen = chosen_apart(w, line);
    Some(within_sides(w, dst, tests.second, yes, chosen))
}

/// The select as two others, by the rule for its class.
fn of_two(w: &mut Walk, dst: Reg, test: Test, yes: Operand, no: Operand) -> Option<Operand>
    requires {
        WalkOk w.old
        × (dst.id < (out_of w.old).nregs)
        × LiveTest (out_of w.old) test
        × Live (out_of w.old) yes
        × Live (out_of w.old) no
    }
    ensures { Blended w.old w.new dst test yes no result }
{
    if class(w.out, dst) == Class::Int {
        return of_guarded(w, dst, test, yes, no);
    }
    of_either(w, dst, test, yes, no)
}

/// Keeps the width that both sides fit on the result, since `by_form` may emit a line on lanes with
/// no such fact.
fn within_sides(w: &mut Walk, dst: Reg, test: Test, yes: Operand, no: Operand) -> Operand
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
    let k = apart::known_of(w, test, yes, no);
    let value = by_form(w, dst, test, yes, no);
    w.narrow(value, k);
    value
}

/// The select of two compared floats as the machine's own choice.
fn of_compared(w: &mut Walk, dst: Reg, test: Test, yes: Operand, no: Operand) -> Option<Operand>
    requires {
        WalkOk w.old
        × (dst.id < (out_of w.old).nregs)
        × Live (out_of w.old) yes
        × Live (out_of w.old) no
    }
    ensures { Blended w.old w.new dst test yes no result }
{
    let line = compared(w, dst, test, yes, no)?;
    if has(&w.t.lanes, line.op, line.w) {
        return Some(lanes::value(w, dst, line));
    }
    None
}

/// The select as a line on lanes, a blend, two selects or one.
fn by_form(w: &mut Walk, dst: Reg, test: Test, yes: Operand, no: Operand) -> Operand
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
    if let Some(value) = numbers::sizes::greater(w, dst, test, yes, no) {
        return value;
    }
    if let Some(value) = numbers::sizes::lesser(w, dst, test, yes, no) {
        return value;
    }
    if let Some(value) = of_compared(w, dst, test, yes, no) {
        return value;
    }
    if let Some(value) = blends::blend(w, dst, test, yes, no) {
        return value;
    }
    if let Some(value) = bases::rebased(w, dst, test, yes, no) {
        return value;
    }
    let plain = spread(w, test);
    signed::select(w, dst, plain, yes, no)
}
