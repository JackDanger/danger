// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Flags in lanes. Where a value is 0 or 1 by tests joined with `And` and `Or`, the masks of the
//! tests are joined, and a row's bit is made from its mask. The walk after this pass drops the
//! lines of the rows whose bits nothing reads, so that in the end the bit is made once.

ghost { from Rattle.machine.specs.Sizes use size };
ghost { from Rattle.mid.specs.Meaning use test as holds };
ghost { from Rattle.mid.specs.Ops use bin };
ghost { from Rattle.simplify_theory.specs.Uses use All, of_test };
ghost { from Rattle.stack.specs.Machine use lifted };
ghost {
  from Rattle.vector.specs.Lanes.Flags use
    AreFlags, Differ, FlagMask, Flagged, IsFound, Joins, flip_of, joined_of, room, unlike
};
ghost { from Rattle.vector.specs.Groups use Held as Owned, Shaped, Wrote, group_of };
ghost { from Rattle.vector.specs.Lanes.Joining use finding, found, masked, masking };
ghost {
  from Rattle.vector.specs.Turns.Moment use
    Keeps, Masks, Pure, Set, Stays, files_of, scene_of, turns, value_of
};
ghost { from Rattle.vector.types use flags-Both as Both };
ghost { from Rattle.vector_theory.specs.Carries use Carries };
ghost { from RattleLemmas.Words use truncate as cut };

use crate::body::{Body, Mask};
use crate::groups::{Group, each, vector};
use machine::{Size, Width};
use mid::{BinOp, Cond, Inst, Operand, Test, VectorOp};
use mid_func::operand::{imm, same};
use shallow::{FixedStack, Nested};
use stack::Step;

/// How many `And`s and `Or`s deep a flag is looked at.
const DEPTH: u32 = 3;

const ROOM: usize = DEPTH as usize;

/// How a flag's masks are made: in lanes of `w`, and `signs` has a bit for each test, set where
/// the lanes' signed order is the one asked for.
#[derive(Clone, Copy)]
pub struct Flag {
    w: Width,
    signs: u32,
}

/// Two flags of one width.
#[derive(Clone, Copy)]
pub struct Both {
    w: Width,
    left: u32,
    right: u32,
}

/// Above the signs of any flag of this depth.
fn room(depth: u32) -> u32
    requires { depth < 3 }
    ensures { result ≡ room depth }
{
    1 << (1u32 << depth)
}

/// The flag of a test, or an `And` or an `Or` of flags of one width.
fn find(b: &Body, a: Operand) -> Option<Flag>
    requires { Set b.now }
    ensures { IsFound (scene_of b.now) 3 a result }
{
    shallow::run(
        &mut Finder { b },
        Side { a, depth: DEPTH },
        FixedStack::<_, ROOM>::new(),
    )
}

#[derive(Drop)]
struct Finder<'r, 'a> {
    b: &'r Body<'a>,
}

#[derive(Clone, Copy)]
struct Side {
    a: Operand,
    depth: u32,
}

/// What a join keeps while one of its sides is looked at.
#[derive(Clone, Copy)]
enum Finding {
    Right(Side),
    /// With the depth of the sides.
    Left(Flag, u32),
}

impl Nested<Side> for Finder<'_, '_> {
    type Frame = Finding;

    type Value = Option<Flag>;

    ghost contract = { lifted finding };

    ghost levels = { found };

    fn start(&mut self, task: Side) -> Step<Side, Finding, Option<Flag>> {
        let Operand::Reg { reg: r } = task.a else {
            return Step::Done(None);
        };
        let Some(row) = self.b.t.writer(self.b.f, r) else {
            return Step::Done(None);
        };
        match self.b.t.row(self.b.f, row) {
            Inst::Set { test, .. } => {
                let order = self.b.order(test, Width::W8);
                Step::Done(Some(Flag {
                    w: order.at,
                    signs: order.signed as u32,
                }))
            }
            Inst::Bin { op, lhs, rhs, .. } if task.depth > 0 && is_join(op) => {
                let depth = task.depth - 1;
                Step::Call(
                    Side { a: lhs, depth },
                    Finding::Right(Side { a: rhs, depth }),
                )
            }
            _ => Step::Done(None),
        }
    }

    fn resume(&mut self, frame: Finding, value: Option<Flag>) -> Step<Side, Finding, Option<Flag>> {
        let Some(flag) = value else {
            return Step::Done(None);
        };
        match frame {
            Finding::Right(right) => Step::Call(right, Finding::Left(flag, right.depth)),
            Finding::Left(left, depth) => {
                if left.w != flag.w {
                    return Step::Done(None);
                }
                let signs = left.signs + room(depth) * flag.signs;
                Step::Done(Some(Flag { w: left.w, signs }))
            }
        }
    }
}

fn is_join(op: BinOp) -> bool
    ensures { result ≡ true → Joins op }
{
    op == BinOp::And || op == BinOp::Or
}

/// The two flags that the operation joins, so that `flags` can give it.
pub fn are_flags(b: &Body, op: BinOp, lhs: Operand, rhs: Operand) -> Option<Both>
    requires { Set b.now }
    ensures { (x : Both) → result ≡ Option.some x → AreFlags (scene_of b.now) op lhs rhs x }
{
    if !is_join(op) {
        return None;
    }
    let x = find(b, lhs)?;
    let y = find(b, rhs)?;
    if x.w != y.w {
        return None;
    }
    Some(Both {
        w: x.w,
        left: x.signs,
        right: y.signs,
    })
}

/// The same lanes, read the other way.
fn flip(m: Mask) -> Mask
    ensures { result ≡ flip_of m }
{
    Mask {
        lanes: m.lanes,
        holds: !m.holds,
    }
}

/// Where both masks' tests come out true.
fn both(b: &mut Body, x: Mask, y: Mask) -> Mask
    requires { Set b.old × Owned b.old.e x.lanes × Shaped b.old.e y.lanes x.lanes.w }
    ensures {
        Shaped b.new.e result.lanes x.lanes.w
        × Keeps b.old b.new
        × Wrote b.old.e b.new.e (λ φ ρ ρ'. (s t : ℕ → Bool)
            → Masks b.old.e.turns ρ x s
            → Masks b.old.e.turns ρ y t
            → Masks b.old.e.turns ρ' result (λ j. s j && t j))
    }
{
    let without = vector(VectorOp::AndNot);
    if x.holds {
        if y.holds {
            let lanes = b.e.wordwise(each(BinOp::And), x.lanes, y.lanes);
            return Mask { lanes, holds: true };
        }
        let lanes = b.e.wordwise(without, y.lanes, x.lanes);
        return Mask { lanes, holds: true };
    }
    if y.holds {
        let lanes = b.e.wordwise(without, x.lanes, y.lanes);
        return Mask { lanes, holds: true };
    }
    let lanes = b.e.wordwise(each(BinOp::Or), x.lanes, y.lanes);
    Mask {
        lanes,
        holds: false,
    }
}

/// Where both tests hold if `and` is set, else where either holds.
fn joined(b: &mut Body, and: bool, x: Mask, y: Mask) -> Mask
    requires { Set b.old × Owned b.old.e x.lanes × Shaped b.old.e y.lanes x.lanes.w }
    ensures {
        Shaped b.new.e result.lanes x.lanes.w
        × Keeps b.old b.new
        × Wrote b.old.e b.new.e (λ φ ρ ρ'. (s t : ℕ → Bool)
            → Masks b.old.e.turns ρ x s
            → Masks b.old.e.turns ρ y t
            → Masks b.old.e.turns ρ' result (joined_of and s t))
    }
{
    if and {
        return both(b, x, y);
    }
    flip(both(b, flip(x), flip(y)))
}

/// Where the flag is 1.
fn mask_of(b: &mut Body, a: Operand, w: Width, signs: u32) -> Mask
    requires { Set b.old × Flagged (scene_of b.old) w 3 a signs }
    ensures { FlagMask b.old b.new a result × (result.lanes.w ≡ w) }
{
    let depth = DEPTH;
    shallow::run(
        b,
        Wanted { a, depth, w, signs },
        FixedStack::<_, ROOM>::new(),
    )
}

#[derive(Clone, Copy)]
struct Wanted {
    a: Operand,
    depth: u32,
    w: Width,
    signs: u32,
}

/// What a join keeps while the mask of one of its sides is made, and whether it is an `And`.
#[derive(Clone, Copy)]
enum Masking {
    Right(Wanted, bool),
    Left(Mask, bool),
}

impl Nested<Wanted> for Body<'_> {
    type Frame = Masking;

    type Value = Mask;

    ghost contract = { lifted masking };

    ghost levels = { masked };

    fn start(&mut self, task: Wanted) -> Step<Wanted, Masking, Mask> {
        let Operand::Reg { reg: r } = task.a else {
            unreachable!()
        };
        let row = self.t.writer(self.f, r).unwrap();
        match self.t.row(self.f, row) {
            Inst::Set { test, .. } => Step::Done(self.mask_in(test, task.w, task.signs == 1)),
            Inst::Bin { op, lhs, rhs, .. } => {
                let depth = task.depth - 1;
                let side = room(depth);
                let left = Wanted {
                    a: lhs,
                    depth,
                    w: task.w,
                    signs: task.signs % side,
                };
                let right = Wanted {
                    a: rhs,
                    signs: task.signs / side,
                    ..left
                };
                Step::Call(left, Masking::Right(right, op == BinOp::And))
            }
            _ => unreachable!(),
        }
    }

    fn resume(&mut self, frame: Masking, mask: Mask) -> Step<Wanted, Masking, Mask> {
        match frame {
            Masking::Right(right, and) => Step::Call(right, Masking::Left(mask, and)),
            Masking::Left(left, and) => Step::Done(joined(self, and, left, mask)),
        }
    }
}

/// The bits that the operation gives of two flags.
pub fn flags(b: &mut Body, op: BinOp, s: Size, lhs: Operand, rhs: Operand, both: Both) -> Group
    requires { Set b.old × AreFlags (scene_of b.old) op lhs rhs both }
    ensures {
        Owned b.new.e result
        × Pure b.old b.new (λ σ μ ρ ρ'. Carries (turns σ) ρ' (group_of result) (λ j.
          bin op (size s) (cut (size s) (value_of σ μ lhs j)) (cut (size s) (value_of σ μ rhs j))))
    }
{
    let x = mask_of(b, lhs, both.w, both.left);
    let y = mask_of(b, rhs, both.w, both.right);
    let m = joined(b, op == BinOp::And, x, y);
    let one = b.e.splat(imm(1), m.lanes.w);
    b.only_if(m, one)
}

fn alike(p: bool, q: bool) -> bool
    ensures { result ≡ cond p q (not q) }
{
    if p { q } else { !q }
}

/// Where one mask's test comes out true, and the other's does not.
fn differ(b: &mut Body, x: Mask, y: Mask) -> Mask
    requires { Set b.old × Owned b.old.e x.lanes × Shaped b.old.e y.lanes x.lanes.w }
    ensures {
        Shaped b.new.e result.lanes x.lanes.w
        × Keeps b.old b.new
        × Wrote b.old.e b.new.e (λ φ ρ ρ'. (s t : ℕ → Bool)
            → Masks b.old.e.turns ρ x s
            → Masks b.old.e.turns ρ y t
            → Masks b.old.e.turns ρ' result (λ j. unlike (s j) (t j)))
    }
{
    let lanes = b.e.wordwise(each(BinOp::Xor), x.lanes, y.lanes);
    let holds = alike(x.holds, y.holds);
    Mask { lanes, holds }
}

/// Where the two flags differ.
fn apart(b: &mut Body, lhs: Operand, rhs: Operand, x: Flag, y: Flag) -> Mask
    requires {
        Set b.old
        × Flagged (scene_of b.old) x.w 3 lhs x.signs
        × Flagged (scene_of b.old) x.w 3 rhs y.signs
    }
    ensures { Owned b.new.e result.lanes × Pure b.old b.new (Differ lhs rhs result) }
{
    let left = mask_of(b, lhs, x.w, x.signs);
    let right = mask_of(b, rhs, x.w, y.signs);
    differ(b, left, right)
}

/// The mask of a test, which may ask whether two flags are alike.
fn of_two(b: &mut Body, test: Test, used: Width) -> Mask
    requires { Set b.old }
    ensures {
        Owned b.new.e result.lanes
        × Pure b.old b.new (λ σ μ ρ ρ'.
          All (Stays σ μ ρ) (of_test test [])
          → Masks (turns σ) ρ' result (λ j. holds (files_of σ μ j) test))
    }
{
    let Test::Int { cond, lhs, rhs, .. } = test else {
        return b.mask(test, used);
    };
    let Some(x) = find(b, lhs) else {
        return b.mask(test, used);
    };
    let Some(y) = find(b, rhs) else {
        return b.mask(test, used);
    };
    if x.w != y.w {
        return b.mask(test, used);
    }
    match cond {
        Cond::Ne => apart(b, lhs, rhs, x, y),
        Cond::Eq => flip(apart(b, lhs, rhs, x, y)),
        _ => b.mask(test, used),
    }
}

/// The mask of a test, for lanes of the width `used`. One that asks whether a flag is set has the
/// flag's own mask.
pub fn tested(b: &mut Body, test: Test, used: Width) -> Mask
    requires { Set b.old }
    ensures {
        Owned b.new.e result.lanes
        × Pure b.old b.new (λ σ μ ρ ρ'.
          All (Stays σ μ ρ) (of_test test [])
          → Masks (turns σ) ρ' result (λ j. holds (files_of σ μ j) test))
    }
{
    let Test::Int { cond, lhs, rhs, .. } = test else {
        return b.mask(test, used);
    };
    if !same(rhs, imm(0)) {
        return of_two(b, test, used);
    }
    let Some(flag) = find(b, lhs) else {
        return b.mask(test, used);
    };
    match cond {
        Cond::Ne => mask_of(b, lhs, flag.w, flag.signs),
        Cond::Eq => flip(mask_of(b, lhs, flag.w, flag.signs)),
        _ => b.mask(test, used),
    }
}
