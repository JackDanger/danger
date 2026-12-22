// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A sum's lanes, folded into its register after the loop.

ghost { from Rattle.lanes_theory.specs.Lane use per };
ghost { from Rattle.lower_build.specs.Emits use Whole };
ghost { from Rattle.machine.specs.Sizes use width };
ghost { from Rattle.machine.types use Size };
ghost { from Rattle.mid.specs.TheConstants use REGS };
ghost { from Rattle.vector.specs.Folding use InOne, Worth };
ghost { from Rattle.vector.specs.Groups use Held as Owned, Shaped, Sound, Wrote, out_of, regs_of };
ghost { from Rattle.vector.specs.Turns.Moment use Keeps, Scene, Set, scene_of };
ghost {
  from Rattle.vector.specs.Sums use
    AllBits, FoldsIn, Joined, LastTurn, Summed, SumsOk, Tipped, nsums_of, sum_at
};
ghost { from Rattle.vector.specs.Turns.Tied use Tied };
ghost { from Rattle.vector.types use groups-Group as Group, roles-Fold as Fold };
ghost { from RattleLemmas.Words use truncate as low };

use crate::body::Body;
use crate::groups::{Group, each, is_wider, vector};
use crate::roles::Fold;
use crate::sums::picked::pick;
use crate::sums::totals::{WORDS, Words, words_by};
use crate::sums::{Held, count, totals};
use machine::{Size, Width};
use mid::{BinOp, Cond, Inst, REGS, Reg, Test, VectorOp};
use mid_func::lanes;
use mid_func::operand::{imm, reg};
use support::word;

/// One word for all of a group's words.
pub fn word_of(a: Group, nth: u32) -> Group
    requires { Sound a × (a.first.id + nth < REGS) }
    ensures { result ≡ record { first = record { id = a.first.id + nth }; step = 0; w = a.w } }
{
    let first = Reg {
        id: a.first.id + nth,
    };
    Group {
        first,
        step: 0,
        w: a.w,
    }
}

pub fn join(b: &mut Body, nth: usize, x: Group, y: Group) -> Group
    requires { Set b.old × (nth < 8) × Owned b.old.e x × Shaped b.old.e y x.w }
    ensures {
        Shaped b.new.e result x.w
        × Keeps b.old b.new
        × Wrote b.old.e b.new.e (λ φ ρ ρ'.
          Joined
            (sum_at (scene_of b.old) nth).fold
            φ x.w
            (ρ x.first.id)
            (ρ y.first.id)
            (ρ' result.first.id))
    }
{
    match b.p.roles.sums[nth].fold {
        Fold::By { op, .. } => b.e.wordwise(each(op), x, y),
        Fold::Picks { order, first } => {
            b.e.must_fill(x.w);
            pick(b, order, first, x, y)
        }
        Fold::Unseen | Fold::Latest => x,
    }
}

/// The words of the sum, joined one after another.
fn join_in_turn(b: &mut Body, held: &Held, nth: usize) -> Group
    requires { Set b.old × SumsOk b.old held.now × (nth < nsums_of b.old) }
    ensures { InOne b.old b.new held.now nth result }
{
    let lanes = held.lanes[nth];
    let mut all = word_of(lanes, 0);
    for q in 1..count(b, held, nth) {
        // The registers ran out within the sum's words.
        if lanes.first.id as usize + q as usize >= REGS {
            b.e.need(false);
            return all;
        }
        all = join(b, nth, all, word_of(lanes, q));
    }
    all
}

/// The words of a sum by `op`, joined half to half.
fn join_halves(b: &mut Body, held: &Held, nth: usize, op: BinOp) -> Group
    requires {
        Set b.old
        × SumsOk b.old held.now
        × (nth < nsums_of b.old)
        × ((s : Size) × ((sum_at (scene_of b.old) nth).fold ≡ Fold.By op s))
    }
    ensures { InOne b.old b.new held.now nth result }
{
    let of = held.lanes[nth];
    let len = words_by(op);
    let one = totals::single(&mut b.e, op, Words { of, len });
    word_of(one.of, 0)
}

/// One word for all the words of the sum.
fn join_words(b: &mut Body, held: &Held, nth: usize) -> Group
    requires { Set b.old × SumsOk b.old held.now × (nth < nsums_of b.old) }
    ensures { InOne b.old b.new held.now nth result }
{
    match b.p.roles.sums[nth].fold {
        Fold::By { op, .. } => join_halves(b, held, nth, op),
        _ => join_in_turn(b, held, nth),
    }
}

/// A word whose first lane stands for all the lanes of `word`.
fn join_lanes(b: &mut Body, nth: usize, word: Group) -> Group
    requires { Set b.old × (nth < 8) × Owned b.old.e word }
    ensures {
        Keeps b.old b.new
        × Shaped b.new.e result word.w
        × Wrote b.old.e b.new.e (λ φ ρ ρ'. (c : Size) (ρ₀ : ℕ → ℕ) (g : Group) (q : ℕ)
            → g.w ≡ word.w
            → FoldsIn (sum_at (scene_of b.old) nth).fold c g.w
            → Worth (sum_at (scene_of b.old) nth).fold c ρ₀ g q (per g.w) (ρ word.first.id)
            → Worth (sum_at (scene_of b.old) nth).fold c ρ₀ g q 1 (ρ' result.first.id))
    }
{
    let mut all = word;
    let mut span = Width::W64;
    while is_wider(span, word.w) {
        span = lanes::half(span);
        let bits = support::word::bits(span) as u64;
        let upper = b.e.shift_lanes(VectorOp::Shr, Width::W64, all, bits);
        all = join(b, nth, all, upper);
    }
    all
}

/// Whether the sum is by `And`, in bytes, and comes to 0 or 1, so that the top bits of lanes tell
/// it.
fn by_bits(b: &Body, held: &Held, nth: usize) -> bool
    requires { Set b.now × SumsOk b.now held.now × (nth < nsums_of b.now) }
    ensures { result ≡ true → AllBits (scene_of b.now) held.now nth }
{
    let sum = b.p.roles.sums[nth];
    let Fold::By { op: BinOp::And, .. } = sum.fold else {
        return false;
    };
    held.lanes[nth].w == Width::W8
        && b.most(reg(sum.tip)) <= 1
        && lanes::has(b.e.set, vector(VectorOp::Tops), Width::W8)
        && lanes::has(b.e.set, vector(VectorOp::Shl), Width::W16)
}

/// A shift takes each byte's low bit to its top. The sum is 1 where all of those are set.
fn total_of_bits(b: &mut Body, held: &Held, nth: usize) -> Reg
    requires {
        Set b.old
        × SumsOk b.old held.now
        × (nth < nsums_of b.old)
        × AllBits (scene_of b.old) held.now nth
    }
    ensures {
        Set b.new
        × (scene_of b.new ≡ scene_of b.old)
        × (b.new.tips ≡ b.old.tips)
        × (b.new.sums ≡ b.old.sums)
        × SumsOk b.new held.now
        × (Whole (out_of b.new.e) → (regs_of b.old.e ≤ result.id) × (result.id < regs_of b.new.e))
        × Wrote b.old.e b.new.e (λ φ ρ ρ'. (σ : Scene)
            → σ ≡ scene_of b.old
            → (area : ℕ) (ρ₀ ρ₁ : ℕ → ℕ) → Tipped b.old held.now
            → Tied σ.f σ.t ρ₀ ρ
            → Summed σ held.now ρ₀ ρ₁ ρ
            → LastTurn σ area ρ₁
            → ρ' result.id ≡ ρ₁ (sum_at σ nth).phi.id)
    }
{
    let words = Words {
        of: held.lanes[nth],
        len: WORDS,
    };
    let high = totals::shifted(&mut b.e, VectorOp::Shl, Width::W16, words, 7);
    let tops = b.e.spare();
    let op = vector(VectorOp::Tops);
    b.e.line(op, Width::W8, reg(tops), high.of.word(0), high.of.word(1));
    let all = b.e.spare();
    let test = Test::Int {
        cond: Cond::Eq,
        w: Width::W32,
        lhs: reg(tops),
        rhs: imm(0xffff),
    };
    b.e.put(Inst::Set { test, dst: all });
    let joined = b.e.scalar(BinOp::And, all, reg(b.p.roles.sums[nth].phi));
    cut(b, word::width_of(held.wholes[nth]), joined)
}

/// The top lane of the sum's last word.
fn total_of_latest(b: &mut Body, held: &Held, nth: usize) -> Reg
    requires {
        Set b.old
        × SumsOk b.old held.now
        × (nth < nsums_of b.old)
        × ((sum_at (scene_of b.old) nth).fold ≡ Fold.Latest)
    }
    ensures {
        Set b.new
        × (scene_of b.new ≡ scene_of b.old)
        × (b.new.tips ≡ b.old.tips)
        × (b.new.sums ≡ b.old.sums)
        × SumsOk b.new held.now
        × (Whole (out_of b.new.e) → (regs_of b.old.e ≤ result.id) × (result.id < regs_of b.new.e))
        × Wrote b.old.e b.new.e (λ φ ρ ρ'. (σ : Scene)
            → σ ≡ scene_of b.old
            → (area : ℕ) (ρ₀ ρ₁ : ℕ → ℕ) → Tipped b.old held.now
            → Tied σ.f σ.t ρ₀ ρ
            → Summed σ held.now ρ₀ ρ₁ ρ
            → LastTurn σ area ρ₁
            → ρ' result.id ≡ ρ₁ (sum_at σ nth).phi.id)
    }
{
    let lanes = held.lanes[nth];
    let whole = b.e.spare();
    let src = lanes.word(WORDS - 1);
    b.e.put(Inst::Move { dst: whole, src });
    let lane = b.e.spare();
    b.e.put(Inst::Bin {
        op: BinOp::Shr,
        s: Size::S64,
        dst: lane,
        lhs: reg(whole),
        rhs: imm(64 - word::bits(lanes.w) as u64),
    });
    lane
}

/// The sum's value after the turns that the words hold.
pub fn total(b: &mut Body, held: &Held, nth: usize) -> Reg
    requires { Set b.old × SumsOk b.old held.now × (nth < nsums_of b.old) }
    ensures {
        Set b.new
        × (scene_of b.new ≡ scene_of b.old)
        × (b.new.tips ≡ b.old.tips)
        × (b.new.sums ≡ b.old.sums)
        × SumsOk b.new held.now
        × (Whole (out_of b.new.e) → (regs_of b.old.e ≤ result.id) × (result.id < regs_of b.new.e))
        × Wrote b.old.e b.new.e (λ φ ρ ρ'. (σ : Scene)
            → σ ≡ scene_of b.old
            → (area : ℕ) (ρ₀ ρ₁ : ℕ → ℕ) → Tipped b.old held.now
            → Tied σ.f σ.t ρ₀ ρ
            → Summed σ held.now ρ₀ ρ₁ ρ
            → LastTurn σ area ρ₁
            → ρ' result.id ≡ ρ₁ (sum_at σ nth).phi.id)
    }
{
    if by_bits(b, held, nth) {
        return total_of_bits(b, held, nth);
    }
    if let Fold::Latest = b.p.roles.sums[nth].fold {
        return total_of_latest(b, held, nth);
    }
    let lanes = held.lanes[nth];
    let one = join_words(b, held, nth);
    let all = join_lanes(b, nth, one);
    let whole = b.e.spare();
    b.e.put(Inst::Move {
        dst: whole,
        src: all.word(0),
    });
    let lane = cut(b, lanes.w, whole);
    let sum = b.p.roles.sums[nth];
    let Fold::By { op, .. } = sum.fold else {
        return lane;
    };
    let joined = b.e.scalar(op, lane, reg(sum.phi));
    cut(b, word::width_of(held.wholes[nth]), joined)
}

pub fn cut(b: &mut Body, from: Width, src: Reg) -> Reg
    requires { Set b.old }
    ensures {
        Keeps b.old b.new
        × (Whole (out_of b.new.e) → (result.id ≡ regs_of b.old.e) × (result.id < regs_of b.new.e))
        × Wrote b.old.e b.new.e
            (λ φ ρ ρ'. src.id < regs_of b.old.e → ρ' result.id ≡ low (width from) (ρ src.id))
    }
{
    let dst = b.e.spare();
    b.e.put(Inst::Zext { from, dst, src });
    dst
}
