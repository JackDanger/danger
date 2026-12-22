// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Sums: each is kept in lanes while the wide loop runs, and folded into its register after.

pub mod dots;
pub mod folding;
mod picked;
pub mod totals;

ghost { from Rattle.lower_build.specs.Emits use Whole };
ghost { from Rattle.machine.specs.Sizes use width };
ghost { from Rattle.machine.types use Size };
ghost { from Rattle.mid.types use Operand };
ghost { from Rattle.vector.specs.Turns.Bounds use Most, Small };
ghost {
  from Rattle.vector.specs.Groups use
    Added, AtMost, Held as Owned, Steady, Wrote, group_of, out_of, regs_of
};
ghost { from Rattle.vector.specs.Turns.Moment use Keeps, Scene, Set, loop, scene_of };
ghost {
  from Rattle.vector.specs.Sums use
    Alone, Begins, Beside, Blank, Closes, Counts, Ends, Fit, FoldsIn, Handed, IsTip, Moved, Named,
    Opens, Pairs, Summed, SumsOk, TipFits, Tipped, Took, TookPart, len_for, nsums_of, row_of,
    sum_at, unit_for, unset_of, whole_of
};
ghost { from Rattle.vector.specs.Turns.Tied use Tied };
ghost { from Rattle.vector.specs.Lanes.Totals use move_line };
ghost { from Rattle.vector.specs.View use len_of };
ghost { from Rattle.vector.types use roles-Fold as Fold };
ghost { from Rattle.vector_theory.specs.Carries use Carries };
ghost { from Rattle.vector_theory.specs.Guards use GivesFrom };
ghost { from Rattle.vector_theory.specs.Lemmas.Across use up_to };
ghost { from RattleLemmas.Tests use Passes as T };
ghost { from RattleLemmas.Widths use bits };

use crate::body::Body;
use crate::bounds::takes_tip;
use crate::groups::{Group, is_wider, vector};
use crate::roles::handed::own_width;
use crate::roles::{Fold, Role, SUMS, Sum};
use crate::widths;
use machine::{Size, Width};
use mid::{BinOp, Inst, Operand, Reg, VectorOp};
use mid_func::lanes;
use mid_func::operand::{imm, reg, same};
use picked::{choose, is_order, replace};
use support::word;
use totals::{WORDS, Words, words_by};

/// The words that hold each sum.
#[derive(Drop)]
pub struct Held {
    pub lanes: [Group; SUMS],
    /// The size that holds each sum when a turn ends.
    pub wholes: [Size; SUMS],
}

/// The width of the lanes in which the sum is held, where `whole` holds it when a turn ends.
fn width(b: &Body, nth: usize, whole: Size) -> Width
    requires { Set b.now × (nth < 8) }
{
    match b.p.roles.sums[nth].fold {
        Fold::By { op: BinOp::Add, .. } if adds_bytes(b, nth) => Width::W64,
        Fold::By {
            op: BinOp::Add | BinOp::Mul,
            ..
        } => word::width_of(whole),
        Fold::By { op: BinOp::And, .. } if !tip_in(b, nth, widest_part(b, nth)) => {
            word::width_of(whole)
        }
        Fold::By { op: BinOp::And, .. } => {
            widths::narrower(widest_part(b, nth), word::width_of(whole))
        }
        Fold::By { .. } => widest_part(b, nth),
        Fold::Unseen | Fold::Picks { .. } => picked_width(b, nth),
        Fold::Latest => own_width(b.f, b.t, &b.p.roles, b.p.roles.sums[nth].tip),
    }
}

/// Whether the sum's last value fits lanes of width `w`.
fn tip_in(b: &Body, nth: usize, w: Width) -> bool
    requires { Set b.now × (nth < 8) }
    ensures {
        result ≡ true
        → Most
            (loop (scene_of b.now))
            (Small b.now.p.now.bounds)
            (Operand.Reg (sum_at (scene_of b.now) nth).tip)
            (2 ^ bits (width w) - 1)
    }
{
    b.most(reg(b.p.roles.sums[nth].tip)) <= word::mask(w)
}

/// Whether lanes hold all that a sum by `And` can come to.
fn tells_tip(b: &Body, held: &Held, nth: usize) -> bool
    requires { Set b.now × SumsOk b.now held.now × (nth < nsums_of b.now) }
    ensures { result ≡ true → TipFits (scene_of b.now) held.now nth }
{
    let w = held.lanes[nth].w;
    match b.p.roles.sums[nth].fold {
        Fold::By { op: BinOp::And, .. } => tip_in(
            b,
            nth,
            widths::narrower(w, word::width_of(held.wholes[nth])),
        ),
        Fold::Latest => tip_in(b, nth, w),
        _ => true,
    }
}

/// Whether lanes of width `w` can take the sum, which `whole` holds.
fn folds_in(fold: Fold, whole: Size, w: Width) -> bool
    ensures { result ≡ true → FoldsIn fold whole w }
{
    match fold {
        Fold::Unseen => false,
        Fold::Latest => true,
        Fold::Picks { order, .. } => is_order(order),
        Fold::By { op: BinOp::Mul, .. } => whole == Size::S32 && w == Width::W32,
        Fold::By { op, s } => {
            let bits = word::width_of(whole);
            let takes = op != BinOp::Add || !is_wider(bits, w);
            let known = op == BinOp::Add || op == BinOp::And || op == BinOp::Or || op == BinOp::Xor;
            known && takes && !is_wider(bits, word::width_of(s))
        }
    }
}

fn widest_part(b: &Body, nth: usize) -> Width
    requires { Set b.now }
{
    let mut widest = Width::W8;
    for row in 0..b.t.len() {
        let role = b.p.roles.of[row];
        let took = b.p.widths.of[row];
        if let Role::Sum { nth: of, .. } = role {
            if let Some(w) = took {
                if of == nth && is_wider(w, widest) {
                    widest = w;
                }
            }
        }
    }
    widest
}

/// Whether the parts are bytes that are added into something wider.
fn adds_bytes(b: &Body, nth: usize) -> bool
    requires { Set b.now }
{
    widest_part(b, nth) == Width::W8 && lanes::has(b.e.set, vector(VectorOp::SumAbs), Width::W8)
}

fn picked_width(b: &Body, nth: usize) -> Width
    requires { Set b.now × (nth < 8) }
{
    if let Some(row) = b.t.writer(b.f, b.p.roles.sums[nth].tip) {
        let took = b.p.widths.of[row];
        if let Some(w) = took {
            return w;
        }
    }
    Width::W64
}

/// The sum's first value is what a row takes from the turn before.
fn open(b: &mut Body, nth: usize)
    requires { Set b.old × (nth < 8) × (length b.old.tips ≡ 8) }
    ensures { Opens b.old b.new nth }
{
    let row_end = b.t.len();
    for row in 0..row_end {
        if let Some(phi) = b.t.carried(b.f, row) {
            if let Inst::Move { dst, .. } = b.t.row(b.f, row) {
                if phi.id == b.p.roles.sums[nth].phi.id {
                    b.tips[nth] = dst;
                    return;
                }
            }
        }
    }
    let _kept = row_end; // The loop's invariant reads this.
    b.e.need(false);
}

fn is_tip(b: &Body, nth: usize, a: Operand) -> bool
    requires { Set b.now × (length b.now.tips ≡ 8) × (nth < 8) }
    ensures { T result → IsTip b.now nth a }
{
    same(b.t.origin(b.f, a), reg(b.tips[nth]))
}

/// Of two operands, the one that is not the sum's last value, which the other must be.
fn part_beside(b: &mut Body, nth: usize, x: Operand, y: Operand) -> Operand
    requires { Set b.old × (length b.old.tips ≡ 8) × (nth < 8) }
    ensures {
        Keeps b.old b.new
        × Added b.old.e b.new.e []
        × (out_of b.new.e ≡ out_of b.old.e)
        × (b.new.e.ok ≡ true → Beside b.old nth x y result)
    }
{
    if is_tip(b, nth, x) {
        return y;
    }
    let holds = is_tip(b, nth, y);
    b.e.need(holds);
    x
}

fn is_fold(b: &Body, nth: usize, op: BinOp, s: Size) -> bool
    requires { Set b.now × (nth < 8) × (length b.now.p.now.roles.sums ≡ 8) }
    ensures { result ≡ true → (sum_at (scene_of b.now) nth).fold ≡ Fold.By op s }
{
    let sum = b.p.roles.sums[nth];
    match sum.fold {
        Fold::By { op: own, s: size } => op == own && s == size,
        _ => false,
    }
}

/// Each sum's last value is what goes to the next turn.
pub fn close(b: &mut Body, held: &Held)
    requires { Set b.old × SumsOk b.old held.now }
    ensures {
        Set b.new
        × (scene_of b.new ≡ scene_of b.old)
        × (b.new.tips ≡ b.old.tips)
        × (b.new.sums ≡ b.old.sums)
        × (b.new.e.ok ≡ true → Tipped b.new held.now)
        × Steady b.old.e b.new.e
        × SumsOk b.new held.now
        × GivesFrom
            (b.old.trip.all.id + 1)
            (out_of b.old.e)
            (out_of b.new.e)
            (λ area ρ ρ'. Closes b.old held.now ρ ρ')
    }
{
    for nth in 0..b.p.roles.nsums {
        send_home(b, held, nth);
    }
}

fn send_home(b: &mut Body, held: &Held, nth: usize)
    requires { Set b.old × SumsOk b.old held.now × (nth < nsums_of b.old) }
    ensures {
        Alone b.old b.new
        × (b.new.e.ok ≡ true → Ends b.old held.now nth)
        × Added b.old.e b.new.e (
            up_to
              (len_for b.old held.now nth)
              (move_line (row_of held.now.lanes nth) (row_of b.old.sums nth)))
    }
{
    let sum = b.p.roles.sums[nth];
    let taken = is_tip(b, nth, reg(sum.phi));
    b.e.need(taken);
    b.e.need(b.tips[nth].id == sum.tip.id);
    let fits = tells_tip(b, held, nth);
    b.e.need(fits);
    let len = count(b, held, nth);
    totals::assign(&mut b.e, held.lanes[nth], b.sums[nth], len);
}

/// What the sum's words start from.
fn unit_of(sum: Sum) -> Operand
    ensures { result ≡ unit_for sum.fold (Operand.Reg sum.phi) }
{
    match sum.fold {
        Fold::By { op: BinOp::And, .. } => imm(u64::MAX),
        Fold::By { op: BinOp::Mul, .. } => imm(lanes::units(Width::W32)),
        Fold::Picks { .. } | Fold::Latest => reg(sum.phi),
        _ => imm(0),
    }
}

/// What stands in the place of a sum that the turn does not have.
pub fn unset(first: Reg) -> Group
    ensures { result ≡ unset_of first }
{
    Group {
        first,
        step: 0,
        w: Width::W64,
    }
}

/// Gives the sums their words, which hold nothing yet.
pub fn names(b: &mut Body) -> Held
    requires {
        Set b.old
        × (b.old.e.turns ≤ 64)
        × (Whole (out_of b.old.e)
            → (b.old.trip.all.id < regs_of b.old.e) × (b.old.f.now.nregs ≤ b.old.trip.all.id))
        × Blank b.old
    }
    ensures { Named b.old b.new result }
{
    let mut held = Held {
        lanes: [unset(b.done); SUMS],
        wholes: [Size::S64; SUMS],
    };
    for nth in 0..b.p.roles.nsums {
        open(b, nth);
        let whole = widths::of_sum(b.f, b.t, &b.p.roles, &b.p.bounds, nth);
        let w = width(b, nth, whole);
        b.e.need(folds_in(b.p.roles.sums[nth].fold, whole, w));
        held.wholes[nth] = whole;
        held.lanes[nth] = match b.p.roles.sums[nth].fold {
            Fold::Picks { .. } => b.e.fresh(w, 1),
            Fold::By { op, .. } => totals::fresh(&mut b.e, w, words_by(op)).of,
            _ => totals::fresh(&mut b.e, w, WORDS).of,
        };
        b.sums[nth] = held.lanes[nth];
    }
    held
}

fn count(b: &Body, held: &Held, nth: usize) -> u32
    requires { Set b.now × SumsOk b.now held.now × (nth < nsums_of b.now) }
    ensures { result ≡ len_for b.now held.now nth }
{
    match b.p.roles.sums[nth].fold {
        Fold::Picks { .. } => b.e.words(held.lanes[nth].w),
        Fold::By { op, .. } => words_by(op),
        _ => WORDS,
    }
}

/// What the words hold before the first turn.
pub fn start(b: &mut Body, held: &Held)
    requires { Set b.old × SumsOk b.old held.now }
    ensures {
        Set b.new
        × (scene_of b.new ≡ scene_of b.old)
        × Steady b.old.e b.new.e
        × GivesFrom (b.old.trip.all.id + 1) (out_of b.old.e) (out_of b.new.e) (λ area ρ ρ'.
          b.new.e.ok ≡ true
          → (σ : Scene) → σ ≡ scene_of b.old
          → (ρ₀ : ℕ → ℕ) → Tied σ.f σ.t ρ₀ ρ
          → ((r : ℕ) → ρ₀ r < 2 ^ 64)
          → Fit σ held.now ρ
          → Summed σ held.now ρ₀ ρ₀ ρ')
    }
{
    for nth in 0..b.p.roles.nsums {
        begin(b, held, nth);
    }
}

fn begin(b: &mut Body, held: &Held, nth: usize)
    requires { Set b.old × SumsOk b.old held.now × (nth < nsums_of b.old) }
    ensures { Alone b.old b.new × Steady b.old.e b.new.e × Begins b.old b.new.e held.now nth }
{
    let unit = unit_of(b.p.roles.sums[nth]);
    let to = held.lanes[nth];
    let from = totals::unit(&mut b.e, unit, to.w);
    let len = count(b, held, nth);
    totals::assign(&mut b.e, to, from, len);
}

/// The products of two lanes of 16 bits, added two by two, if the part is such a product.
fn paired_products(b: &mut Body, part: Operand) -> Option<Words>
    requires { Set b.old }
    ensures { Pairs b.old b.new part result }
{
    let Operand::Reg { reg: r } = part else {
        return None;
    };
    let Some(row) = b.t.writer(b.f, r) else {
        return None;
    };
    let Inst::Bin {
        op: BinOp::Mul,
        lhs,
        rhs,
        ..
    } = b.t.row(b.f, row)
    else {
        return None;
    };
    if b.most(lhs) | b.most(rhs) > 0x7fff {
        return None;
    }
    let x = b.value(lhs, Width::W16);
    let y = b.value(rhs, Width::W16);
    b.e.must_fill(Width::W16);
    let sums = b.e.wordwise(vector(VectorOp::MulAdd), x, y);
    let len = b.e.words(Width::W16);
    let of = sums.at(Width::W32);
    Some(Words { of, len })
}

/// The group as a part of a sum by `op`.
fn take_group(b: &mut Body, held: &Held, nth: usize, op: BinOp, a: Group, most: u64)
    requires {
        Set b.old
        × SumsOk b.old held.now
        × (nth < nsums_of b.old)
        × ((s : Size) × ((sum_at (scene_of b.old) nth).fold ≡ Fold.By op s))
        × Owned b.old.e a
    }
    ensures {
        Moved b.old b.new held.now nth
        × Wrote b.old.e b.new.e (λ φ ρ ρ'. (f : ℕ → ℕ)
            → Carries b.old.e.turns ρ (group_of a) f
            → AtMost b.old.e.turns f most
            → Took op
                (whole_of held.now nth)
                b.old.e.turns ρ ρ'
                (row_of b.old.sums nth)
                (row_of b.new.sums nth)
                f)
    }
{
    let to = b.sums[nth];
    let part = if op == BinOp::Add {
        totals::added(&mut b.e, a, most, to.w)
    } else {
        b.e.must_fill(to.w);
        b.e.need(most <= word::mask(to.w) || !is_wider(word::width_of(held.wholes[nth]), to.w));
        let of = b.e.resized(a, to.w, most);
        let len = b.e.words(to.w);
        Words { of, len }
    };
    b.sums[nth] = totals::taken(&mut b.e, to, op, part);
}

pub fn add_plain(b: &mut Body, held: &Held, nth: usize, op: BinOp, part: Operand, w: Width)
    requires {
        Set b.old
        × SumsOk b.old held.now
        × (nth < nsums_of b.old)
        × ((s : Size) × ((sum_at (scene_of b.old) nth).fold ≡ Fold.By op s))
    }
    ensures { Moved b.old b.new held.now nth × TookPart b.old b.new held.now nth op part }
{
    let to = b.sums[nth];
    if op == BinOp::Add && is_wider(to.w, Width::W16) && is_wider(w, Width::W8) {
        if let Some(pairs) = paired_products(b, part) {
            let wide = totals::widened(&mut b.e, pairs, to.w);
            b.sums[nth] = totals::taken(&mut b.e, to, op, wide);
            return;
        }
    }
    let a = b.value(part, w);
    let most = b.most(part);
    take_group(b, held, nth, op, a, most);
}

/// Gives lanes to each row that takes a value from the turn before, once that value has lanes.
pub fn hand_on(b: &mut Body, held: &Held)
    requires { Set b.old × SumsOk b.old held.now }
    ensures { Handed b.old b.new held.now }
{
    for back in 0..b.p.roles.nsums {
        hand_one(b, held, b.p.roles.nsums - 1 - back);
    }
}

/// The lanes of the row that takes the sum from the turn before, once the sum's tip has lanes.
fn hand_one(b: &mut Body, held: &Held, nth: usize)
    requires { Set b.old × SumsOk b.old held.now × (nth < nsums_of b.old) }
    ensures { Handed b.old b.new held.now }
{
    let sum = b.p.roles.sums[nth];
    if let Fold::Latest = sum.fold {
        if b.has_lanes(sum.tip) && !b.has_lanes(sum.prior) {
            b.e.need(b.trip.way == 1 && takes_tip(b.f, b.t, sum));
            let before = held.lanes[nth];
            let now = b.value(reg(sum.tip), before.w);
            let lanes = b.e.slid(before.word(WORDS - 1), now);
            b.set_lanes(sum.prior, lanes);
        }
    }
}

fn is_latest(b: &Body, nth: usize) -> bool
    requires { Set b.now × (nth < nsums_of b.now) }
    ensures { T result → (sum_at (scene_of b.now) nth).fold ≡ Fold.Latest }
{
    match b.p.roles.sums[nth].fold {
        Fold::Latest => true,
        _ => false,
    }
}

pub fn add(b: &mut Body, held: &Held, row: usize, nth: usize)
    requires {
        Set b.old
        × SumsOk b.old held.now
        × (row < len_of b.old.f.now b.old.t.now)
        × (nth < nsums_of b.old)
    }
    ensures { Counts b.old b.new held.now }
{
    match b.t.row(b.f, row) {
        Inst::Bin {
            op,
            s,
            dst,
            lhs,
            rhs,
        } if !b.p.roles.is_guarded[row] => {
            if !is_fold(b, nth, op, s) {
                b.e.need(false);
                return;
            }
            let part = part_beside(b, nth, lhs, rhs);
            match b.p.widths.of[row] {
                Some(w) => dots::add_part(b, held, nth, op, part, w),
                None => b.e.need(false),
            }
            b.tips[nth] = dst;
        }
        Inst::Select { test, dst, yes, no } => {
            choose(b, held, row, nth, test, yes, no);
            b.tips[nth] = dst;
        }
        Inst::Move { src, .. } if is_latest(b, nth) => replace(b, held, row, nth, src),
        _ => {}
    }
}
