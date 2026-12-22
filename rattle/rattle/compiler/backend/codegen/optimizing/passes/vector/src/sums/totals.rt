// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Words of which only the total of the lanes counts.

ghost { from Rattle.lower_build.specs.Emits use Whole };
ghost { from Rattle.machine.types use Width };
ghost {
  from Rattle.vector.specs.Groups use
    Added, Held, LastWords, Ready as IsReady, Sound, Steady, Wrote, out_of, regs_of, splat_of,
    twice_of as twiceAs
};
ghost {
  from Rattle.vector.specs.Lanes.Totals use
    Across, Adds, Halved, Kept, Made, Paired, SameSum, Shifted, Takes, Within as InWords,
    first_of as first_of_, move_line, unit_of, words_by
};
ghost { from Rattle.vector_theory.specs.Guards use Gives };
ghost { from Rattle.vector_theory.specs.Lemmas.Across use up_to };

use crate::groups::{Emitter, Group, each, is_wider, vector};
use ids::Class;
use machine::{Size, Width};
use mid::{BinOp, Inst, LaneOp, Operand, Reg, VectorOp};
use mid_func::operand::{imm, reg};
use mid_func::{build, lanes};
use support::word;

/// A sum takes this many words, one vector register, whatever the count of turns.
pub const WORDS: u32 = 2;

/// A sum by `Add`, `Or` or `Xor` takes this many, the widest register.
const ADDED_WORDS: u32 = 4;

/// A product waits long for the one before, so it takes four such registers.
const MULTIPLIED_WORDS: u32 = 16;

/// The words of a sum by the operation.
pub fn words_by(op: BinOp) -> u32
    ensures { result ≡ words_by op }
{
    match op {
        BinOp::Add | BinOp::Or | BinOp::Xor => ADDED_WORDS,
        BinOp::Mul => MULTIPLIED_WORDS,
        _ => WORDS,
    }
}

/// The first `len` words of a group.
#[derive(Clone, Copy)]
pub struct Words {
    pub of: Group,
    pub len: u32,
}

pub fn fresh(e: &mut Emitter, w: Width, len: u32) -> Words
    requires { IsReady e.old × (1 ≤ len) × (len ≤ 1024) }
    ensures {
        Added e.old e.new []
        × InWords e.new result
        × (result.of.w ≡ w)
        × (result.len ≡ len)
        × Made e.old e.new result
    }
{
    let first = build::fresh(e.out, Class::Float);
    for counter in 1..len {
        build::fresh(e.out, Class::Float);
    }
    let of = Group { first, step: 1, w };
    Words { of, len }
}

/// Joins the upper half of the words to the lower.
fn halved(e: &mut Emitter, op: BinOp, a: Words) -> Words
    requires { IsReady e.old × InWords e.old a × (2 ≤ a.len) }
    ensures {
        InWords e.new result
        × (result.of.w ≡ a.of.w)
        × (result.len ≡ a.len / 2)
        × Wrote e.old e.new (λ φ ρ ρ'. Halved φ ρ ρ' op result a)
    }
{
    let made = fresh(e, a.of.w, a.len / 2);
    e.need(a.len % 2 == 0);
    for q in 0..made.len {
        let upper = a.of.word(q + made.len);
        e.line(each(op), a.of.w, made.of.word(q), a.of.word(q), upper);
    }
    made
}

/// One word with the total of all.
pub fn single(e: &mut Emitter, op: BinOp, a: Words) -> Words
    requires { IsReady e.old × InWords e.old a }
    ensures {
        InWords e.new result
        × (result.of.w ≡ a.of.w)
        × (result.len ≡ 1)
        × Wrote e.old e.new (λ φ ρ ρ'. Kept ρ ρ' op result a)
    }
{
    let mut less = a;
    while less.len > 1 {
        less = halved(e, op, less);
    }
    less
}

/// The operation at the width `at` on each word of `a` and that word of `b`, as lanes of the width
/// `to`.
fn across(e: &mut Emitter, op: LaneOp, at: Width, to: Width, a: Words, b: Group) -> Words
    requires { IsReady e.old × InWords e.old a × InWords e.old (first_of_ b a.len) }
    ensures {
        InWords e.new result
        × (result.of.w ≡ to)
        × (result.len ≡ a.len)
        × Wrote e.old e.new (λ φ ρ ρ'. Across φ ρ ρ' op at result a (first_of_ b a.len))
    }
{
    let made = fresh(e, to, a.len);
    for q in 0..a.len {
        e.line(op, at, made.of.word(q), a.of.word(q), b.word(q));
    }
    made
}

/// Each lane of the width `at`, shifted.
pub fn shifted(e: &mut Emitter, shift: VectorOp, at: Width, a: Words, by: u64) -> Words
    requires { IsReady e.old × InWords e.old a }
    ensures {
        InWords e.new result
        × (result.len ≡ a.len)
        × Wrote e.old e.new (λ φ ρ ρ'. Shifted φ ρ ρ' shift at result a by)
    }
{
    let made = fresh(e, at, a.len);
    let op = vector(shift);
    for q in 0..a.len {
        e.line(op, at, made.of.word(q), a.of.word(q), imm(by));
    }
    made
}

/// The lanes added two by two, at twice the width.
fn pairs(e: &mut Emitter, a: Words) -> Words
    requires { IsReady e.old × InWords e.old a × ¬ (a.of.w ≡ Width.W64) }
    ensures {
        InWords e.new result
        × (result.of.w ≡ twiceAs a.of.w)
        × (result.len ≡ a.len)
        × Wrote e.old e.new (λ φ ρ ρ'. Paired φ ρ ρ' result a)
    }
{
    let w = a.of.w;
    let to = lanes::twice(w);
    let mask = e.splat(imm(word::mask(w)), to);
    let low = across(e, each(BinOp::And), to, to, a, mask);
    let high = shifted(e, VectorOp::Shr, to, a, word::bits(w) as u64);
    across(e, each(BinOp::Add), to, to, low, high.of)
}

/// Lanes of twice the width with the same sum. Four lanes' sum fits one, so the words may be
/// halved.
fn doubled(e: &mut Emitter, a: Words) -> Words
    requires { IsReady e.old × InWords e.old a × ¬ (a.of.w ≡ Width.W64) }
    ensures {
        InWords e.new result
        × (result.of.w ≡ twiceAs a.of.w)
        × Wrote e.old e.new (λ φ ρ ρ'. SameSum ρ ρ' result a)
    }
{
    let wide = pairs(e, a);
    if wide.len > ADDED_WORDS {
        halved(e, BinOp::Add, wide)
    } else {
        wide
    }
}

/// Lanes of the width `to` with the same sum.
pub fn widened(e: &mut Emitter, a: Words, to: Width) -> Words
    requires { IsReady e.old × InWords e.old a }
    ensures {
        InWords e.new result
        × (e.new.ok ≡ true → result.of.w ≡ to)
        × Wrote e.old e.new (λ φ ρ ρ'. SameSum ρ ρ' result a)
    }
{
    let mut now = a;
    while is_wider(to, now.of.w) {
        now = doubled(e, now);
    }
    e.need(now.of.w == to);
    now
}

/// Lanes of the width `to` whose sum is that of the group's lanes, which are at most `most`.
pub fn added(e: &mut Emitter, a: Group, most: u64, to: Width) -> Words
    requires { IsReady e.old × Held e.old a × (e.old.turns ≤ 64) }
    ensures {
        InWords e.new result
        × (e.new.ok ≡ true → result.of.w ≡ to)
        × Wrote e.old e.new (λ φ ρ ρ'. Adds e.old.turns ρ ρ' result a most)
    }
{
    let len = e.words(a.w);
    e.must_fill(a.w);
    e.need(!is_wider(to, a.w) || most <= word::mask(a.w));
    if a.w == Width::W8 && to == Width::W64 {
        let of = e.with(vector(VectorOp::SumAbs), a, 0).at(to);
        return Words { of, len };
    }
    if a.w == Width::W16 && is_wider(to, a.w) && most <= 0x7fff {
        let of = e.with(vector(VectorOp::MulAdd), a, 1).at(Width::W32);
        return widened(e, Words { of, len }, to);
    }
    widened(e, Words { of: a, len }, to)
}

/// The sum's words with the part taken in.
pub fn taken(e: &mut Emitter, sum: Group, op: BinOp, part: Words) -> Group
    requires { IsReady e.old × InWords e.old (first_of_ sum (words_by op)) × InWords e.old part }
    ensures {
        InWords e.new (first_of_ result (words_by op))
        × (result.w ≡ sum.w)
        × Wrote e.old e.new (λ φ ρ ρ'.
          Takes ρ ρ' op (first_of_ result (words_by op)) (first_of_ sum (words_by op)) part)
        × (Whole (out_of e.new) → regs_of e.old ≤ result.first.id)
    }
{
    let len = words_by(op);
    let mut less = part;
    while less.len > len {
        less = halved(e, op, less);
    }
    e.need(less.of.w == sum.w);
    let made = fresh(e, sum.w, len).of;
    for q in 0..len {
        if q < less.len {
            e.line(each(op), sum.w, made.word(q), sum.word(q), less.of.word(q));
        } else {
            let dst = Reg {
                id: made.first.id + q,
            };
            let src = sum.word(q);
            e.put(Inst::Move { dst, src });
        }
    }
    made
}

/// One word for all: the number as it is, or the register's low bits in each lane.
pub fn unit(e: &mut Emitter, of: Operand, w: Width) -> Group
    requires { IsReady e.old }
    ensures {
        Steady e.old e.new
        × Sound result
        × (result.step ≡ 0)
        × (Whole (out_of e.new) → regs_of e.old ≤ result.first.id)
        × Gives (out_of e.old) (out_of e.new) (λ area ρ ρ'. ρ' result.first.id ≡ unit_of w ρ of)
    }
{
    let src = match of {
        Operand::Imm { .. } => of,
        Operand::Reg { reg: whole } => {
            let general = in_general(e, whole);
            reg(spread(e, general, w))
        }
    };
    let made = e.fresh(w, 0);
    e.put(Inst::Move {
        dst: made.first,
        src,
    });
    made
}

fn spread(e: &mut Emitter, src: Reg, w: Width) -> Reg
    requires { IsReady e.old }
    ensures {
        Steady e.old e.new
        × Gives (out_of e.old) (out_of e.new) (λ area ρ ρ'. ρ' result.id ≡ splat_of w (ρ src.id))
    }
{
    let low = e.spare();
    e.put(Inst::Zext {
        from: w,
        dst: low,
        src,
    });
    let dst = e.spare();
    e.put(Inst::Bin {
        op: BinOp::Mul,
        s: Size::S64,
        dst,
        lhs: reg(low),
        rhs: imm(lanes::units(w)),
    });
    dst
}

/// The register in a general register: it may be of another class, which the lines of `spread`
/// may not read.
fn in_general(e: &mut Emitter, src: Reg) -> Reg
    requires { IsReady e.old }
    ensures {
        Steady e.old e.new
        × Gives (out_of e.old) (out_of e.new) (λ area ρ ρ'. ρ' result.id ≡ ρ src.id)
    }
{
    let dst = e.spare();
    e.put(Inst::Move { dst, src: reg(src) });
    dst
}

/// The last words of the group, as many as a sum takes.
pub fn last(e: &mut Emitter, a: Group) -> Group
    requires { IsReady e.old × Held e.old a }
    ensures { LastWords e.old e.new a result }
{
    let len = e.words(a.w);
    e.must_fill(a.w);
    e.need(len >= WORDS);
    let made = fresh(e, a.w, WORDS).of;
    if len < WORDS {
        return made;
    }
    let from = len - WORDS;
    for q in 0..WORDS {
        let dst = Reg {
            id: made.first.id + q,
        };
        let src = a.word(from + q);
        e.put(Inst::Move { dst, src });
    }
    made
}

/// Moves the first `len` words of `from` to `to`.
pub fn assign(e: &mut Emitter, to: Group, from: Group, len: u32)
    requires { IsReady e.old × Sound to × Sound from × (len ≤ 1024) }
    ensures { Added e.old e.new (up_to len (move_line to from)) × (regs_of e.new ≡ regs_of e.old) }
{
    for q in 0..len {
        let dst = Reg {
            id: to.first.id + q,
        };
        let src = from.word(q);
        build::push(e.out, Inst::Move { dst, src });
    }
}
