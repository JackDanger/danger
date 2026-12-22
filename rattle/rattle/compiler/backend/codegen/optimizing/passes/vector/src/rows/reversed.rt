// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Lanes in the opposite order, for a range that runs against the counter.

ghost { from Rattle.lower_build.specs.Emits use Whole };
ghost { from Rattle.machine.types use Width };
ghost { from Rattle.mid.types use Inst, Operand, Reg-Type as Reg };
ghost {
  from Rattle.vector.specs.Groups use
    Held, Older, Ready as IsReady, Shaped, Wrote, group_of, out_of, regs_of, words_of
};
ghost {
  from Rattle.vector.specs.Turns.Moment use
    Did, Gets, Keeps, Knows, Set, Stored, scene_of, turns, value_of
};
ghost { from Rattle.vector.specs.Turns.Ranged use range_of };
ghost {
  from Rattle.vector.specs.Lanes.Reversed use
    LookedUp, Opposite, Reverses, high_of, pair_of, pick_of, place_of, sources_of, table_of
};
ghost { from Rattle.vector.specs.View use len_of, row_at };
ghost { from Rattle.vector_theory.specs.Carries use Carries };

use crate::body::Body;
use crate::groups::{Emitter, Group, each};
use expand::emit::into_new;
use machine::Width;
use mid::{Addr, BinOp, LaneOp, Operand, Reg};
use mid_func::operand::{imm, reg};
use support::word;

/// A count of turns, the other way.
pub fn negated(e: &mut Emitter, count: Reg) -> Reg
    requires { IsReady e.old × (Whole (out_of e.old) → count.id < regs_of e.old) }
    ensures {
        (Whole (out_of e.new) → result.id < regs_of e.new)
        × Wrote e.old e.new (λ φ ρ ρ'. ρ' result.id ≡ (2 ^ 64 - ρ count.id % 2 ^ 64) % 2 ^ 64)
    }
{
    let zero = into_new(e.out, imm(0));
    e.scalar(BinOp::Sub, zero, reg(count))
}

/// For each byte of a word whose lanes come in the opposite order, the byte that it comes from.
fn sources(w: Width) -> u64
    ensures { result ≡ sources_of w }
{
    if w == Width::W8 {
        0x0001_0203_0405_0607
    } else {
        0x0100_0302_0504_0706
    }
}

/// The lower of the two words of `n` that word `q` is made from. Words go by pairs, which selection
/// joins to the two words of a register.
fn pair(n: u32, q: u32) -> u32
    requires { (q < n) × (n ≤ 1024) × (n % 2 ≡ 0) }
    ensures { result ≡ pair_of n q }
{
    n + q % 2 - 2 - q
}

/// How word `q` takes its lanes from its pair, as lanes of 32 bits.
fn pick(w: Width, q: u32) -> LaneOp
    ensures { result ≡ pick_of w q }
{
    match (w == Width::W32, q % 2 == 0) {
        (true, true) => LaneOp::Pick { low: 3, high: 2 },
        (true, false) => LaneOp::Pick { low: 1, high: 0 },
        (false, true) => LaneOp::Pick { low: 2, high: 3 },
        (false, false) => LaneOp::Pick { low: 0, high: 1 },
    }
}

/// Lanes of 32 or 64 bits in the opposite order.
fn by_picks(e: &mut Emitter, a: Group) -> Group
    requires {
        IsReady e.old
        × Held e.old a
        × ((a.w ≡ Width.W32) ⊎ (a.w ≡ Width.W64))
        × (words_of e.old.turns a.w % 2 ≡ 0)
    }
    ensures {
        Shaped e.new result a.w
        × (e.new.turns ≡ e.old.turns)
        × Wrote e.old e.new (λ φ ρ ρ'. Opposite (words_of e.old.turns a.w) ρ ρ' result a)
    }
{
    let n = e.words(a.w);
    let made = e.fresh(a.w, 1);
    for q in 0..n {
        let low = pair(n, q);
        e.line(
            pick(a.w, q),
            Width::W32,
            made.word(q),
            a.word(low),
            a.word(low + 1),
        );
    }
    made
}

/// Whether word `q` looks in the high word of its pair. An even word's bytes lie there.
fn in_high(q: u32, other: bool) -> bool
    ensures { result ≡ high_of other q }
{
    (q % 2 == 0) != other
}

/// The word of `a` that word `q` of `n` looks in.
fn table(n: u32, q: u32, other: bool) -> u32
    requires { (q < n) × (n ≤ 1024) × (n % 2 ≡ 0) }
    ensures { result ≡ table_of other n q }
{
    let low = pair(n, q);
    if in_high(q, other) { low + 1 } else { low }
}

fn place(q: u32, below: Operand, above: Operand) -> Operand
    ensures { result ≡ place_of q below above }
{
    if q % 2 == 0 { below } else { above }
}

/// One look-up for each word, at the places `below` for an even word and `above` for an odd one. A
/// word's bytes lie in one word of its pair. With `other` it looks in the other word and finds
/// nothing, which is how selection wants the four look-ups of a pair, to join them.
fn looked_up(e: &mut Emitter, a: Group, below: Operand, above: Operand, other: bool) -> Group
    requires {
        IsReady e.old
        × Held e.old a
        × (words_of e.old.turns a.w % 2 ≡ 0)
        × Older e.old below
        × Older e.old above
    }
    ensures {
        Shaped e.new result a.w
        × (result.step ≡ 1)
        × (e.new.turns ≡ e.old.turns)
        × Wrote e.old e.new (LookedUp (words_of e.old.turns a.w) below above other result a)
    }
{
    let n = e.words(a.w);
    let made = e.fresh(a.w, 1);
    for q in 0..n {
        let op = LaneOp::Lookup {
            high: in_high(q, other),
        };
        let at = place(q, below, above);
        e.line(op, Width::W8, made.word(q), a.word(table(n, q, other)), at);
    }
    made
}

/// Lanes of 8 or 16 bits in the opposite order. The pair of words is the table of each look-up.
fn by_lookups(e: &mut Emitter, a: Group) -> Group
    requires {
        IsReady e.old
        × Held e.old a
        × ((a.w ≡ Width.W8) ⊎ (a.w ≡ Width.W16))
        × (words_of e.old.turns a.w % 2 ≡ 0)
    }
    ensures {
        Shaped e.new result a.w
        × (e.new.turns ≡ e.old.turns)
        × Wrote e.old e.new (λ φ ρ ρ'. Opposite (words_of e.old.turns a.w) ρ ρ' result a)
    }
{
    let from = sources(a.w);
    let above = e.splat(imm(from), Width::W64).word(0);
    let below = e
        .splat(imm(from + 0x0808_0808_0808_0808), Width::W64)
        .word(0);
    let first = looked_up(e, a, below, above, true);
    let second = looked_up(e, a, below, above, false);
    e.wordwise(each(BinOp::Or), first, second)
}

/// The lanes of all the words, in the opposite order.
pub fn reversed(e: &mut Emitter, a: Group) -> Group
    requires { IsReady e.old × Held e.old a }
    ensures {
        Shaped e.new result a.w × Wrote e.old e.new (λ φ ρ ρ'. Reverses e.old.turns ρ ρ' result a)
    }
{
    e.must_fill(a.w);
    if e.words(a.w) % 2 != 0 {
        e.need(false);
        return a;
    }
    if a.w == Width::W32 || a.w == Width::W64 {
        return by_picks(e, a);
    }
    by_lookups(e, a)
}

/// A row of a range that runs against the counter: the loads take the range's lowest words, and the
/// turns come in the opposite order.
pub fn against(b: &mut Body, row: usize, w: Width, addr: Addr) -> Group
    requires {
        Set b.old
        × (row < len_of b.old.f.now b.old.t.now)
        × ((d : Reg) × (row_at b.old.f.now b.old.t.now row ≡ Inst.Load w d addr))
        × ((range_of b.old.p.now.ranges row).against ≡ true)
    }
    ensures {
        Shaped b.new.e result w
        × Keeps b.old b.new
        × Did b.old b.new
            (λ σ μ ρ m. Knows σ μ b.old.groups ρ × Stored σ μ b.old.waiting row ρ m)
            (λ σ μ m ρ' m'.
              (m' ≡ m)
              × ((d : Reg)
                  → row_at σ.f σ.t row ≡ Inst.Load w d addr
                  → Carries (turns σ) ρ' (group_of result) (value_of σ μ (Operand.Reg d))))
    }
{
    let done = negated(&mut b.e, b.done);
    let way = word::neg(b.trip.way);
    let at = b.address(row, addr, done, way);
    let lanes = b.e.load(w, at);
    reversed(&mut b.e, lanes)
}

/// A store of such a row: the lanes turn round, and go to the range's lowest words. It never waits
/// for a neighbor, since it fills its stride.
pub fn store_against(b: &mut Body, row: usize, addr: Addr, lanes: Group)
    requires {
        Set b.old
        × (row < len_of b.old.f.now b.old.t.now)
        × Held b.old.e lanes
        × (b.old.waiting ≡ Option.none)
        × ((range_of b.old.p.now.ranges row).against ≡ true)
    }
    ensures {
        Set b.new
        × (scene_of b.new ≡ scene_of b.old)
        × (b.new.groups ≡ b.old.groups)
        × (b.new.waiting ≡ b.old.waiting)
        × (b.new.tips ≡ b.old.tips)
        × (b.new.sums ≡ b.old.sums)
        × Did b.old b.new
            (λ σ μ ρ m.
              Knows σ μ b.old.groups ρ
              × Stored σ μ b.old.waiting row ρ m
              × Gets σ μ row addr lanes ρ)
            (λ σ μ m ρ' m'. Stored σ μ b.new.waiting (row + 1) ρ' m')
    }
{
    let done = negated(&mut b.e, b.done);
    let way = word::neg(b.trip.way);
    let at = b.address(row, addr, done, way);
    let turned = reversed(&mut b.e, lanes);
    b.e.store(at, turned);
}
