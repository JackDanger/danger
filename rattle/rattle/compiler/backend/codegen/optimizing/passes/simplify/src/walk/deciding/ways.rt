// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A value is written by `Select`s among numbers. This finds the one test under which it is a given
//! number.

pub mod differences;
mod standing;

ghost { from Rattle.machine.specs.Sizes use width };
ghost { from Rattle.machine.types use Width };
ghost { from Rattle.mid.specs.Meaning use Regs, operand, test as test_of };
ghost { from Rattle.mid.types use Cond, Func, Operand, Test-Type as Test };
ghost {
  from Rattle.simplify.specs.Rules.Ways use
    IsEquality, Met, Named, Narrowed, Picked as Picked_, RulesOutSign, Selects, Sides, Suits,
    Turned, WayAt, WayIs, ask_levels, asking
};
ghost { from Rattle.simplify.specs.Walk.Conditions use LiveTest };
ghost { from Rattle.simplify.specs.Walk.Told use Live, Readable as Readable_ };
ghost {
  from Rattle.simplify.types use walk-deciding-ways-Way as Way, walk-tables-values-Values as Values
};
ghost { from Rattle.stack.specs.Machine use lifted };
ghost { from Rattle.walk_rules.specs.Lemmas.Tests use tests, unsigned };
ghost { from RattleLemmas.Tests use Passes as T };
ghost { from RattleLemmas.Widths use of_bool as bool_byte };
ghost { from RattleLemmas.Words use truncate as cut };

use crate::values::eval;
use crate::walk::tables::values::{Values, def, resolved};
use machine::Width;
use mid::{Cond, Func, Inst, Operand, Test};
use mid_func::operand::same;
use shallow::{FixedStack, Nested, run};
use stack::Step;
use standing::Standing;
use support::word;

/// Where something holds.
#[derive(Clone, Copy)]
pub enum Way {
    Never,
    Always,
    When { test: Test },
    /// Where two floats compare in one of several ways, which no one test says.
    Floats { at: Standing },
    Unknown,
}

pub fn is_equality(cond: Cond) -> bool
    ensures { T result → IsEquality cond }
{
    cond == Cond::Eq || cond == Cond::Ne
}

/// Whether the condition reads words with this order.
fn suits(cond: Cond, signed: bool) -> bool
    ensures { T result → Suits signed cond }
{
    match cond {
        Cond::Eq | Cond::Ne => true,
        Cond::Ult | Cond::Ule | Cond::Ugt | Cond::Uge => !signed,
        Cond::Slt | Cond::Sle | Cond::Sgt | Cond::Sge => signed,
    }
}

/// The condition that holds where the first word is less, equal or greater, as asked. There is
/// none for all three, or for none of them.
fn cond_of(less: bool, equal: bool, greater: bool, signed: bool) -> Option<Cond>
    ensures { Named less equal greater signed result }
{
    match (less, equal, greater) {
        (false, true, false) => Some(Cond::Eq),
        (true, false, true) => Some(Cond::Ne),
        (true, false, false) => Some(if signed { Cond::Slt } else { Cond::Ult }),
        (true, true, false) => Some(if signed { Cond::Sle } else { Cond::Ule }),
        (false, false, true) => Some(if signed { Cond::Sgt } else { Cond::Ugt }),
        (false, true, true) => Some(if signed { Cond::Sge } else { Cond::Uge }),
        (false, false, false) | (true, true, true) => None,
    }
}

fn both_hold(a: Cond, b: Cond, x: u64, y: u64) -> bool
    ensures { result ≡ (tests a Width.W8 x y && tests b Width.W8 x y) }
{
    eval::compare(a, Width::W8, x, y) & eval::compare(b, Width::W8, x, y)
}

/// Where both conditions hold of the same operands.
fn both_conds(a: Cond, b: Cond, w: Width, lhs: Operand, rhs: Operand) -> Way
    ensures { Narrowed a b w lhs rhs result }
{
    let signed = !suits(a, false) || !suits(b, false);
    if !suits(a, signed) || !suits(b, signed) {
        return Way::Unknown;
    }
    let less = both_hold(a, b, 0, 1);
    let equal = both_hold(a, b, 0, 0);
    let greater = both_hold(a, b, 1, 0);
    match cond_of(less, equal, greater, signed) {
        Some(cond) => Way::When {
            test: Test::Int { cond, w, lhs, rhs },
        },
        None => { if less { Way::Always } else { Way::Never } }
    }
}

/// Whether the condition holds only where neither side is negative: it asks for no less than a
/// number that is not.
fn rules_out_sign(cond: Cond, w: Width, rhs: Operand) -> bool
    ensures { T result → RulesOutSign cond w rhs }
{
    let Operand::Imm { bits } = rhs else {
        return false;
    };
    if word::low(w, bits) > word::mask(w) >> 1 {
        return false;
    }
    match cond {
        Cond::Sge => true,
        Cond::Sgt => true,
        _ => false,
    }
}

fn with_sign(cond: Cond) -> Cond
    ensures { unsigned result ≡ unsigned cond }
{
    match cond {
        Cond::Ult => Cond::Slt,
        Cond::Ule => Cond::Sle,
        Cond::Ugt => Cond::Sgt,
        Cond::Uge => Cond::Sge,
        _ => cond,
    }
}

/// As `both_conds`. The walk drops the sign of a test under one that rules it out, and here the
/// test gets it back.
fn both_in_turn(a: Cond, b: Cond, w: Width, lhs: Operand, rhs: Operand) -> Way
    ensures { Narrowed a b w lhs rhs result }
{
    if rules_out_sign(a, w, rhs) {
        return both_conds(a, with_sign(b), w, lhs, rhs);
    }
    both_conds(a, b, w, lhs, rhs)
}

fn both_tests(a: Test, b: Test) -> Way
    ensures { Met (Way.When a) (Way.When b) result }
{
    let Test::Int { cond, w, lhs, rhs } = a else {
        return standing::both(Way::When { test: a }, Way::When { test: b });
    };
    let Test::Int {
        cond: other,
        w: width,
        lhs: x,
        rhs: y,
    } = b
    else {
        return Way::Unknown;
    };
    if w != width {
        Way::Unknown
    } else if same(lhs, x) && same(rhs, y) {
        both_in_turn(cond, other, w, lhs, rhs)
    } else if same(lhs, y) && same(rhs, x) {
        both_conds(cond, eval::swapped(other), w, lhs, rhs)
    } else {
        Way::Unknown
    }
}

impl Way {
    pub fn not(self) -> Way
        ensures { Turned self result }
    {
        match self {
            Way::Never => Way::Always,
            Way::Always => Way::Never,
            Way::When { test } => match test {
                Test::Int { cond, w, lhs, rhs } => Way::When {
                    test: Test::Int {
                        cond: eval::negated(cond),
                        w,
                        lhs,
                        rhs,
                    },
                },
                Test::Float { .. } => standing::not(self),
            },
            Way::Floats { .. } => standing::not(self),
            Way::Unknown => Way::Unknown,
        }
    }

    pub fn and(self, other: Way) -> Way
        ensures { Met self other result }
    {
        match (self, other) {
            (Way::Unknown, _) => Way::Unknown,
            (Way::Never, _) | (_, Way::Never) => Way::Never,
            (Way::Always, _) => other,
            (_, Way::Always) => self,
            (Way::When { test }, Way::When { test: second }) => both_tests(test, second),
            _ => standing::both(self, other),
        }
    }
}

/// Where `yes` holds with `holds`, or `no` without it.
pub fn chosen(holds: Way, yes: Way, no: Way) -> Way
    ensures { Picked_ holds yes no result }
{
    let with = holds.and(yes);
    let without = holds.not().and(no);
    with.not().and(without.not()).not()
}

fn flag_is(test: Test, n: u64) -> Way
    ensures {
        Sides (Way.When test ∷ []) result
        × ((ρ : Regs) → WayAt result ρ (eqb (bool_byte (test_of ρ test)) n))
    }
{
    if n == 1 {
        Way::When { test }
    } else if n == 0 {
        Way::When { test }.not()
    } else {
        Way::Never
    }
}

/// Where the word itself is the number. It never is one that has more bits than are read.
fn word_is(x: Operand, number: Number) -> Way
    ensures {
        Sides (Way.When (Test.Int Cond.Eq number.w x (Operand.Imm number.n)) ∷ []) result
        × ((ρ : Regs) → WayAt result ρ (eqb (cut (width number.w) (operand ρ x)) number.n))
    }
{
    if word::low(number.w, number.n) != number.n {
        return Way::Never;
    }
    let test = Test::Int {
        cond: Cond::Eq,
        w: number.w,
        lhs: x,
        rhs: Operand::Imm { bits: number.n },
    };
    Way::When { test }
}

#[derive(Clone, Copy)]
pub struct Selected {
    pub test: Test,
    pub yes: Operand,
    pub no: Operand,
}

/// How many selects are looked through, one behind another.
const MAX_DEPTH: usize = 4;

const ROOM: usize = MAX_DEPTH + 1;

/// What the low `w` bits of a word are to be, and how many selects may be looked through.
#[derive(Clone, Copy)]
pub struct Number {
    w: Width,
    n: u64,
    depth: usize,
}

/// Asks where a word, or what a select gives, is the number.
#[derive(Clone, Copy)]
pub enum Ask {
    Word(Operand, Number),
    Select(Selected, Number),
}

/// A select that waits for the answer for one side, the other side, or the value that it tests.
#[derive(Clone, Copy)]
pub enum Waits {
    Yes(Selected, Number),
    No { test: Test, yes: Way, depth: usize },
    Tested {
        test: Test,
        cond: Cond,
        yes: Way,
        no: Way,
    },
}

#[derive(Drop)]
pub struct Asking<'a> {
    out: &'a Func,
    v: &'a Values,
}

impl Nested<Ask> for Asking<'_> {
    type Frame = Waits;

    type Value = Way;

    ghost contract = { lifted asking };

    ghost levels = { ask_levels };

    #[inline]
    fn start(&mut self, ask: Ask) -> Step<Ask, Waits, Way> {
        let (x, number) = match ask {
            Ask::Word(x, number) => (x, number),
            Ask::Select(of, number) => {
                return Step::Call(Ask::Word(of.yes, number), Waits::Yes(of, number));
            }
        };
        if let Operand::Imm { bits } = resolved(self.out, self.v, x) {
            return if word::low(number.w, bits) == number.n {
                Step::Done(Way::Always)
            } else {
                Step::Done(Way::Never)
            };
        }
        match def(self.out, self.v, x) {
            Inst::Select { test, yes, no, .. } if number.depth > 0 => {
                let depth = number.depth - 1;
                let (of, number) = (Selected { test, yes, no }, Number { depth, ..number });
                Step::Call(Ask::Word(yes, number), Waits::Yes(of, number))
            }
            Inst::Set { test, .. } => Step::Done(flag_is(test, number.n)),
            _ => Step::Done(word_is(x, number)),
        }
    }

    #[inline]
    fn resume(&mut self, select: Waits, found: Way) -> Step<Ask, Waits, Way> {
        match select {
            Waits::Yes(of, number) => {
                let (test, depth) = (of.test, number.depth);
                Step::Call(
                    Ask::Word(of.no, number),
                    Waits::No {
                        test,
                        yes: found,
                        depth,
                    },
                )
            }
            Waits::No { test, yes, depth } => match test {
                Test::Int {
                    cond,
                    w,
                    lhs,
                    rhs: Operand::Imm { bits },
                } if is_equality(cond) => {
                    let n = word::low(w, bits);
                    let tested = Ask::Word(lhs, Number { w, n, depth });
                    Step::Call(
                        tested,
                        Waits::Tested {
                            test,
                            cond,
                            yes,
                            no: found,
                        },
                    )
                }
                _ => Step::Done(chosen(Way::When { test }, yes, found)),
            },
            // A test of a value picked by comparing floats is stated of those floats.
            Waits::Tested {
                test,
                cond,
                yes,
                no,
            } => {
                let holds = asked(cond, found);
                if standing::is_of_floats(holds) {
                    Step::Done(chosen(holds, yes, no))
                } else {
                    Step::Done(chosen(Way::When { test }, yes, no))
                }
            }
        }
    }
}

/// Where the test passes, from where its two sides are equal.
fn asked(cond: Cond, equal: Way) -> Way
    requires { IsEquality cond }
    ensures {
        (out : Func) (v : Values) (x : Operand) (w : Width) (n : ℕ)
        → WayIs out v x (λ y. eqb (cut (width w) y) (cut (width w) n)) equal
        → WayIs out v x (λ y. tests cond w y n) result
    }
{
    if cond == Cond::Eq { equal } else { equal.not() }
}

/// Where `x` passes a test for the number `n`.
pub fn passes(out: &Func, v: &Values, x: Operand, cond: Cond, w: Width, n: u64) -> Way
    requires { Readable_ out.now v.now × Live out.now x × IsEquality cond }
    ensures { WayIs out.now v.now x (λ y. tests cond w y n) result }
{
    let (n, depth) = (word::low(w, n), MAX_DEPTH);
    let ask = Ask::Word(x, Number { w, n, depth });
    asked(
        cond,
        run(&mut Asking { out, v }, ask, FixedStack::<_, ROOM>::new()),
    )
}

/// Where the select gives 1.
pub fn gives_one(out: &Func, v: &Values, of: Selected) -> Way
    requires {
        Readable_ out.now v.now × LiveTest out.now of.test × Live out.now of.yes × Live out.now of.no
    }
    ensures {
        Selects out.now v.now of.test of.yes of.no (λ y. eqb (cut (width Width.W64) y) 1) result
    }
{
    let (w, depth) = (Width::W64, MAX_DEPTH);
    let ask = Ask::Select(of, Number { w, n: 1, depth });
    run(&mut Asking { out, v }, ask, FixedStack::<_, ROOM>::new())
}
