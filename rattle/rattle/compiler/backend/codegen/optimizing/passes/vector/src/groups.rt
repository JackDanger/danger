// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A value of several turns as the lanes of some words, and the operations on such values.

mod resizing;
mod slides;

ghost { from Rattle.lower_build.specs.Emits use InTables, Whole };
ghost { from Rattle.machine.specs.Sizes use width };
ghost { from Rattle.machine.types use Width };
ghost { from Rattle.mid.specs.Graph use line_of, plain };
ghost { from Rattle.mid.specs.Meaning use operand };
ghost { from Rattle.mid.specs.Ops use bin };
ghost { from Rattle.mid.types use Inst, LaneOp, Operand, Reg-Type as Reg, VectorOp };
ghost { from Rattle.simplify_theory.specs.Uses use OfReg };
ghost {
  from Rattle.vector.specs.Groups use
    Added, AtMost, Fills, FourLanes, GotAt, GotFused, Held, IsReg, Later, Narrow, New, Parted,
    PartedBy, Reachable, Ready as IsReady, Shaped, Shifts, Sound, Splat, Wrote, below_in, count_of,
    group_of, op_of, out_of, pair_at, reg_at, regs_of, splat_of, twice_of, word_in, words_of
};
ghost { from Rattle.vector_theory.specs.Carries use Carries, word_of };
ghost { from Rattle.vector_theory.specs.Lemmas.Across use up_to, word_at };
ghost { from Rattle.vector_theory.specs.Lemmas.Carrying.Lanewise use Got };
ghost { from Rattle.vector_theory.specs.Lemmas.Carrying.Rows use Precise };
ghost { from Rattle.vector_theory.specs.Lemmas.Carrying.Widths use Zipped };
ghost { from RattleLemmas.Lanes use ones_if };
ghost { from RattleLemmas.Widths use Width as W, bytes, w64 };
ghost { from RattleLemmas.Words use sign_extend as extend, truncate as cut };

use expand::emit::{bin, into_new};
use ids::Class;
use machine::{Float, Size, Width};
use mid::{Addr, BinOp, BlockOp, Both, Func, Inst, LaneOp, LaneSet, Operand, Reg, VectorOp};
use mid_func::operand::{imm, reg};
use mid_func::{build, lanes};
use support::word;

/// Words from `first` on, with lanes of `w` bits. With a step of 0 one word serves for all.
#[derive(Clone, Copy)]
pub struct Group {
    pub first: Reg,
    pub step: u32,
    pub w: Width,
}

impl Group {
    pub fn word(self, nth: u32) -> Operand
        requires { Sound self × (nth < 2 ^ 15) }
        ensures { result ≡ word_in self nth }
    {
        reg(self.reg(nth))
    }

    fn reg(self, nth: u32) -> Reg
        requires { Sound self × (nth < 2 ^ 15) }
        ensures { result ≡ reg_at self nth }
    {
        let id = self.first.id + self.step * nth;
        Reg { id }
    }

    /// Two words as the halves of a number of 128 bits.
    fn both(self, low: u32, high: u32) -> Both
        requires { Sound self × (low < 2 ^ 15) × (high < 2 ^ 15) }
        ensures { result ≡ pair_at self low high }
    {
        Both {
            low: self.reg(low),
            high: self.reg(high),
        }
    }

    /// The word below the `nth`, which for the first is `before`.
    fn below(self, before: Operand, nth: u32) -> Operand
        requires { Sound self × (nth < 2 ^ 15) }
        ensures { result ≡ below_in before self nth }
    {
        if nth == 0 { before } else { self.word(nth - 1) }
    }

    /// The same words, with lanes of another width.
    pub fn at(self, w: Width) -> Group
        ensures { result ≡ record { first = self.first; step = self.step; w = w } }
    {
        Group {
            first: self.first,
            step: self.step,
            w,
        }
    }
}

fn fused_op(f: Float) -> BlockOp
    ensures { result ≡ op_of f }
{
    match f {
        Float::F32 => BlockOp::FusedSingles,
        Float::F64 => BlockOp::FusedDoubles,
    }
}

pub fn is_wider(a: Width, b: Width) -> bool
    ensures { result ≡ ltb (bytes (width b)) (bytes (width a)) }
{
    word::bytes(a) > word::bytes(b)
}

pub fn each(op: BinOp) -> LaneOp
    ensures { result ≡ LaneOp.Each op }
{
    LaneOp::Each { op }
}

pub fn vector(op: VectorOp) -> LaneOp
    ensures { result ≡ LaneOp.Vector op }
{
    LaneOp::Vector { op }
}

/// What writes the lines for `turns` turns at once. `ok` falls where a line has no rule.
#[derive(Drop)]
pub struct Emitter<'a> {
    pub out: &'a mut Func,
    pub set: &'a LaneSet,
    pub turns: u32,
    pub ok: bool,
    /// Some line works on lanes.
    pub works: bool,
}

impl Emitter<'_> {
    /// How many words a value of this width takes.
    pub fn words(&self, w: Width) -> u32
        requires { self.now.turns ≤ 1024 }
        ensures { result ≡ words_of self.now.turns w }
    {
        (self.turns * word::bytes(w) + 7) / 8
    }

    fn count(&self, w: Width, step: u32) -> u32
        requires { self.now.turns ≤ 1024 }
        ensures { result ≡ count_of self.now.turns w step }
    {
        if step == 0 { 1 } else { self.words(w) }
    }

    /// `ok` falls unless this holds.
    pub fn need(&mut self, holds: bool)
        requires { IsReady self.old }
        ensures {
            Added self.old self.new []
            × (out_of self.new ≡ out_of self.old)
            × (self.new.ok ≡ true → holds ≡ true)
        }
    {
        self.ok &= holds;
    }

    /// `ok` falls where lanes of this width leave their last word part empty.
    pub fn must_fill(&mut self, w: Width)
        requires { IsReady self.old }
        ensures {
            Added self.old self.new []
            × (out_of self.new ≡ out_of self.old)
            × (self.new.ok ≡ true → Fills self.old.turns w)
        }
    {
        self.need(self.turns * word::bytes(w) % 8 == 0);
    }

    pub fn fresh(&mut self, w: Width, step: u32) -> Group
        requires { IsReady self.old × (step ≤ 1) }
        ensures {
            Added self.old self.new []
            × Shaped self.new result w
            × (result.step ≡ step)
            × New self.old self.new result
        }
    {
        let first = build::fresh(self.out, Class::Float);
        let counter_end = self.count(w, step);
        let mut counter = 1;
        while counter < counter_end {
            build::fresh(self.out, Class::Float);
            counter += 1;
        }
        Group { first, step, w }
    }

    /// A new register for a number.
    pub fn spare(&mut self) -> Reg
        requires { IsReady self.old }
        ensures {
            Added self.old self.new []
            × (Whole (out_of self.new)
                → (result.id ≡ regs_of self.old) × (regs_of self.new ≡ regs_of self.old + 1))
        }
    {
        build::fresh(self.out, Class::Int)
    }

    pub fn put(&mut self, inst: Inst)
        requires {
            IsReady self.old
            × InTables (out_of self.old) inst
            × (line_of (out_of self.old) inst ≡ plain inst)
        }
        ensures {
            Added self.old self.new (plain inst ∷ []) × (regs_of self.new ≡ regs_of self.old)
        }
    {
        build::push(self.out, inst);
    }

    /// An operation on whole words, into a new register.
    pub fn scalar(&mut self, op: BinOp, lhs: Reg, rhs: Operand) -> Reg
        requires { IsReady self.old }
        ensures {
            (Whole (out_of self.new) → result.id < regs_of self.new)
            × Wrote self.old self.new
                (λ φ ρ ρ'. ρ' result.id ≡ bin op w64 (cut w64 (ρ lhs.id)) (cut w64 (operand ρ rhs)))
        }
    {
        bin(self.out, op, Size::S64, lhs, rhs)
    }

    pub fn line(&mut self, op: LaneOp, w: Width, to: Operand, lhs: Operand, rhs: Operand)
        requires { IsReady self.old × IsReg to }
        ensures {
            ((d : Reg)
              → to ≡ Operand.Reg d
              → Added self.old self.new (plain (Inst.Lanes op w d lhs rhs) ∷ []))
            × (regs_of self.new ≡ regs_of self.old)
        }
    {
        let Operand::Reg { reg: dst } = to else {
            unreachable!()
        };
        // `simplify` or `expand` writes a quotient out, so it needs no rule of its own.
        self.need(lanes::has(self.set, op, w) || lanes::same(op, vector(VectorOp::Quotient)));
        self.works = true;
        let inst = Inst::Lanes {
            op,
            w,
            dst,
            lhs,
            rhs,
        };
        build::push(self.out, inst);
    }

    /// The low bits of the operand in every lane.
    pub fn splat(&mut self, of: Operand, w: Width) -> Group
        requires { IsReady self.old }
        ensures {
            Shaped self.new result w
            × (result.step ≡ 0)
            × Wrote self.old self.new (λ φ ρ ρ'.
              Splat ρ' result (operand ρ of)
              × ((n : ℕ) → of ≡ Operand.Imm n → ρ' result.first.id ≡ splat_of w n))
        }
    {
        let src = match of {
            Operand::Imm { bits } => imm(word::mul(word::low(w, bits), lanes::units(w))),
            Operand::Reg { .. } if w == Width::W64 => of,
            Operand::Reg { .. } if w == Width::W32 => return self.doubled(of),
            Operand::Reg { .. } => {
                let whole = into_new(self.out, of);
                let low = build::fresh(self.out, Class::Int);
                let cut = Inst::Zext {
                    from: w,
                    dst: low,
                    src: whole,
                };
                build::push(self.out, cut);
                reg(bin(self.out, BinOp::Mul, Size::S64, low, imm(lanes::units(w))))
            }
        };
        let made = self.fresh(w, 0);
        let dst = made.first;
        build::push(self.out, Inst::Move { dst, src });
        made
    }

    /// The low half of the word, twice.
    fn doubled(&mut self, of: Operand) -> Group
        requires { IsReady self.old }
        ensures {
            Shaped self.new result Width.W32
            × (result.step ≡ 0)
            × Wrote self.old self.new (λ φ ρ ρ'. Splat ρ' result (operand ρ of))
        }
    {
        let dst = build::fresh(self.out, Class::Float);
        build::push(self.out, Inst::Move { dst, src: of });
        let made = self.fresh(Width::W32, 0);
        let zip = vector(VectorOp::ZipLow);
        self.line(zip, Width::W32, made.word(0), reg(dst), reg(dst));
        made
    }

    fn put_fused(&mut self, inst: Inst)
        requires {
            IsReady self.old
            × InTables (out_of self.old) inst
            × (line_of (out_of self.old) inst ≡ plain inst)
        }
        ensures {
            Added self.old self.new (plain inst ∷ []) × (regs_of self.new ≡ regs_of self.old)
        }
    {
        self.works = true;
        build::push(self.out, inst);
    }

    /// `a * b + c` in each lane, with one rounding, as lines on pairs of words. A lone word stands
    /// for both of a pair.
    pub fn fused(&mut self, f: Float, a: Group, b: Group, c: Group) -> Group
        requires {
            IsReady self.old
            × Precise f a.w
            × Held self.old a
            × Held self.old b
            × Held self.old c
            × (b.w ≡ a.w)
            × (c.w ≡ a.w)
        }
        ensures {
            Shaped self.new result a.w
            × Wrote self.old self.new (λ φ ρ ρ'.
              GotFused self.old.turns φ ρ ρ' f
                (group_of result)
                (group_of a)
                (group_of b)
                (group_of c))
        }
    {
        let made = self.fresh(a.w, a.step | b.step | c.step);
        let n = self.count(a.w, made.step);
        let op = fused_op(f);
        for q in 0..n {
            let low = q - q % 2;
            let high = if low + 1 < n { low + 1 } else { low };
            self.put_fused(Inst::Block {
                op,
                high: q % 2 == 1,
                dst: made.reg(q),
                a: a.both(low, high),
                b: b.both(low, high),
                c: c.both(low, high),
            });
        }
        made
    }

    /// An operation that works on each word alone, at the width of `a`.
    pub fn wordwise(&mut self, op: LaneOp, a: Group, b: Group) -> Group
        requires { IsReady self.old × Held self.old a × Shaped self.old b a.w }
        ensures {
            Shaped self.new result a.w
            × Wrote self.old self.new
                (λ φ ρ ρ'. Got self.old.turns φ ρ ρ' (group_of result) op (group_of a) (group_of b))
            × Later self.old self.new result
        }
    {
        let made = self.fresh(a.w, a.step | b.step);
        let q_end = self.count(a.w, made.step);
        for q in 0..q_end {
            self.line(op, a.w, made.word(q), a.word(q), b.word(q));
        }
        let _kept = q_end; // The loop's invariant reads this.
        made
    }

    pub fn with(&mut self, op: LaneOp, a: Group, bits: u64) -> Group
        requires { IsReady self.old × Held self.old a }
        ensures {
            Shaped self.new result a.w
            × Wrote self.old self.new (λ φ ρ ρ'.
              GotAt self.old.turns φ ρ ρ' (group_of result) op a.w (group_of a) (splat_of a.w bits))
        }
    {
        let b = self.splat(imm(bits), a.w);
        self.wordwise(op, a, b)
    }

    /// Each lane of the width `w`, shifted by the number in `count`.
    pub fn shift_all(&mut self, op: VectorOp, w: Width, a: Group, count: Operand) -> Group
        requires {
            IsReady self.old
            × Held self.old a
            × (Whole (out_of self.old) → OfReg (λ x. x < regs_of self.old) count)
        }
        ensures {
            Shaped self.new result a.w
            × Wrote self.old self.new (λ φ ρ ρ'.
              GotAt self.old.turns φ ρ ρ'
                (group_of result)
                (LaneOp.Vector op)
                w
                (group_of a)
                (operand ρ count))
        }
    {
        let made = self.fresh(a.w, a.step);
        let q_end = self.count(a.w, a.step);
        for q in 0..q_end {
            self.line(vector(op), w, made.word(q), a.word(q), count);
        }
        let _kept = q_end; // The loop's invariant reads this.
        made
    }

    pub fn shift_lanes(&mut self, op: VectorOp, w: Width, a: Group, count: u64) -> Group
        requires { IsReady self.old × Held self.old a }
        ensures {
            Shaped self.new result a.w
            × Wrote self.old self.new (λ φ ρ ρ'.
              GotAt self.old.turns φ ρ ρ' (group_of result) (LaneOp.Vector op) w (group_of a) count)
        }
    {
        self.shift_all(op, w, a, imm(count))
    }

    /// A shift by less than the width. Bytes shift as lanes of 16 bits, and lose what crossed.
    pub fn shift(&mut self, op: VectorOp, a: Group, count: u64) -> Group
        requires { IsReady self.old × Held self.old a }
        ensures {
            Shaped self.new result a.w
            × Wrote self.old self.new (λ φ ρ ρ'. (by : W → ℕ → ℕ → ℕ) (f : ℕ → ℕ)
                → Shifts op by
                → Carries self.old.turns ρ (group_of a) f
                → Carries self.old.turns ρ'
                    (group_of result)
                    (λ j. by (width a.w) (cut (width a.w) (f j)) count))
        }
    {
        if count == 0 {
            return a;
        }
        self.need(count < word::bits(a.w) as u64);
        if lanes::has(self.set, vector(op), a.w)
            || op == VectorOp::Sar
            || count >= 8
            || a.w != Width::W8
        {
            return self.shift_lanes(op, a.w, a, count);
        }
        let crossed = self.shift_lanes(op, Width::W16, a, count);
        let kept = if op == VectorOp::Shl {
            0xff << count
        } else {
            0xff >> count
        };
        self.with(each(BinOp::And), crossed, kept)
    }

    /// Lanes of twice the width, whose upper halves are the lanes of `upper`.
    pub fn zipped(&mut self, a: Group, upper: Group) -> Group
        requires {
            IsReady self.old × Held self.old a × Shaped self.old upper a.w × ¬ (a.w ≡ Width.W64)
        }
        ensures {
            Shaped self.new result (twice_of a.w)
            × (result.step ≡ 1)
            × (self.new.ok ≡ true → Fills self.old.turns a.w)
            × Wrote self.old self.new (λ φ ρ ρ'.
              Zipped self.old.turns φ ρ ρ'
                (group_of result)
                a.w
                (group_of a)
                (λ q. ρ (word_of (group_of upper) q)))
        }
    {
        self.zipped_by(a, upper, a.w)
    }

    /// Lanes of twice the width of `a`, by operations at `by`: `low` gives those of the low half of
    /// each word, and `high` the rest.
    fn parted_by(
        &mut self,
        low: VectorOp,
        high: VectorOp,
        a: Group,
        upper: Group,
        by: Width,
    ) -> Group
        requires {
            IsReady self.old × Held self.old a × Shaped self.old upper a.w × ¬ (a.w ≡ Width.W64)
        }
        ensures {
            Shaped self.new result (twice_of a.w)
            × (result.step ≡ 1)
            × (self.new.ok ≡ true → Fills self.old.turns a.w)
            × Wrote self.old self.new (λ φ ρ ρ'.
              PartedBy self.old.turns φ ρ ρ' by low high
                (group_of result)
                (group_of a)
                (group_of upper))
        }
    {
        self.must_fill(a.w);
        let made = self.fresh(lanes::twice(a.w), 1);
        let q_end = self.words(made.w);
        for q in 0..q_end {
            let op = if q % 2 == 0 { low } else { high };
            let from = q / 2;
            self.line(vector(op), by, made.word(q), a.word(from), upper.word(from));
        }
        let _kept = q_end; // The loop's invariant reads this.
        made
    }

    /// The lanes of `by` in `a` and in `upper`, in turn, as lanes of twice the width of `a`.
    pub fn zipped_by(&mut self, a: Group, upper: Group, by: Width) -> Group
        requires {
            IsReady self.old × Held self.old a × Shaped self.old upper a.w × ¬ (a.w ≡ Width.W64)
        }
        ensures {
            Shaped self.new result (twice_of a.w)
            × (result.step ≡ 1)
            × (self.new.ok ≡ true → Fills self.old.turns a.w)
            × Wrote self.old self.new (λ φ ρ ρ'.
              PartedBy self.old.turns φ ρ ρ' by VectorOp.ZipLow VectorOp.ZipHigh
                (group_of result)
                (group_of a)
                (group_of upper))
        }
    {
        self.parted_by(VectorOp::ZipLow, VectorOp::ZipHigh, a, upper, by)
    }

    /// The lanes of four groups in turn, `a`, `b`, `c` and `d`, in one of four times their width.
    pub fn four_in_turn(&mut self, a: Group, b: Group, c: Group, d: Group) -> Group
        requires {
            IsReady self.old
            × Held self.old a
            × Shaped self.old b a.w
            × Shaped self.old c a.w
            × Shaped self.old d a.w
            × Narrow a.w
        }
        ensures {
            Shaped self.new result (twice_of (twice_of a.w))
            × (result.step ≡ 1)
            × (self.new.ok ≡ true → Fills self.old.turns (twice_of a.w))
            × Wrote self.old self.new (λ φ ρ ρ'.
              FourLanes self.old.turns φ ρ ρ'
                (group_of result)
                a.w
                (group_of a)
                (group_of b)
                (group_of c)
                (group_of d))
        }
    {
        let w = a.w;
        let even = self.zipped_by(a, c, w);
        let odd = self.zipped_by(b, d, w);
        self.zipped_by(even, odd, w)
    }

    /// What `parted_by` gives at the width of the lanes.
    pub fn parted(&mut self, low: VectorOp, high: VectorOp, a: Group, b: Group) -> Group
        requires {
            IsReady self.old × Held self.old a × Held self.old b × (a.w ≡ b.w) × ¬ (a.w ≡ Width.W64)
        }
        ensures {
            Shaped self.new result (twice_of a.w)
            × Wrote self.old self.new (λ φ ρ ρ'.
              Parted self.old.turns φ ρ ρ' low high (group_of result) (group_of a) (group_of b))
        }
    {
        self.parted_by(low, high, a, b, a.w)
    }

    /// The whole products of signed lanes.
    pub fn long_products(&mut self, a: Group, b: Group) -> Group
        requires {
            IsReady self.old × Held self.old a × Held self.old b × (a.w ≡ b.w) × ¬ (a.w ≡ Width.W64)
        }
        ensures {
            Shaped self.new result (twice_of a.w)
            × Wrote self.old self.new (λ φ ρ ρ'. (f g : ℕ → ℕ)
                → Carries self.old.turns ρ (group_of a) f
                → Carries self.old.turns ρ (group_of b) g
                → Carries self.old.turns ρ' (group_of result) (λ j.
                  extend (width a.w) (width (twice_of a.w)) (cut (width a.w) (f j))
                  * extend (width a.w) (width (twice_of a.w)) (cut (width a.w) (g j))))
        }
    {
        self.parted(VectorOp::MulLongLow, VectorOp::MulLongHigh, a, b)
    }

    /// `yes` where the mask has ones, and else `no`.
    pub fn blend(&mut self, mask: Group, yes: Group, no: Group) -> Group
        requires {
            IsReady self.old
            × Held self.old mask
            × Shaped self.old yes mask.w
            × Shaped self.old no mask.w
        }
        ensures {
            Shaped self.new result mask.w
            × Wrote self.old self.new (λ φ ρ ρ'. (t : ℕ → Bool) (f g : ℕ → ℕ)
                → Carries self.old.turns ρ (group_of mask) (λ j. ones_if (width mask.w) (t j))
                → Carries self.old.turns ρ (group_of yes) f
                → Carries self.old.turns ρ (group_of no) g
                → Carries self.old.turns ρ' (group_of result) (λ j. cond (t j) (f j) (g j)))
            × Later self.old self.new result
        }
    {
        let on = self.wordwise(each(BinOp::And), mask, yes);
        let off = self.wordwise(vector(VectorOp::AndNot), mask, no);
        self.wordwise(each(BinOp::Or), on, off)
    }

    /// The products of lanes that are at most `most`.
    pub fn product(&mut self, a: Group, b: Group, most: u64) -> Group
        requires { IsReady self.old × Held self.old a × Shaped self.old b a.w }
        ensures {
            Shaped self.new result a.w
            × Wrote self.old self.new (λ φ ρ ρ'. (f g : ℕ → ℕ)
                → AtMost self.old.turns f most
                → AtMost self.old.turns g most
                → Carries self.old.turns ρ (group_of a) f
                → Carries self.old.turns ρ (group_of b) g
                → Carries self.old.turns ρ' (group_of result) (λ j. f j * g j))
        }
    {
        if a.w == Width::W64 && most <= 0xffff_ffff {
            return self.wordwise(vector(VectorOp::MulWide), a, b);
        }
        self.wordwise(each(BinOp::Mul), a, b)
    }

    pub fn load(&mut self, w: Width, addr: Addr) -> Group
        requires { IsReady self.old × Reachable addr }
        ensures {
            Shaped self.new result w
            × (result.step ≡ 1)
            × New self.old self.new result
            × (self.new.ok ≡ true → Fills self.old.turns w)
            × Added self.old self.new (
                up_to (words_of self.old.turns w) (λ q.
                  plain
                    (Inst.Load Width.W64 (record { id = result.first.id + q }) (word_at addr q))))
        }
    {
        self.must_fill(w);
        let made = self.fresh(w, 1);
        let q_end = self.words(w);
        for q in 0..q_end {
            let inst = Inst::Load {
                w: Width::W64,
                dst: Reg {
                    id: made.first.id + q,
                },
                addr: past(addr, q),
            };
            build::push(self.out, inst);
        }
        let _kept = q_end; // The loop's invariant reads this.
        made
    }

    pub fn store(&mut self, addr: Addr, a: Group)
        requires { IsReady self.old × Sound a × Reachable addr }
        ensures {
            (self.new.ok ≡ true → Fills self.old.turns a.w)
            × (regs_of self.new ≡ regs_of self.old)
            × Added self.old self.new (
                up_to
                  (words_of self.old.turns a.w)
                  (λ q. plain (Inst.Store Width.W64 (word_at addr q) (word_in a q))))
        }
    {
        self.must_fill(a.w);
        let q_end = self.words(a.w);
        for q in 0..q_end {
            let inst = Inst::Store {
                w: Width::W64,
                addr: past(addr, q),
                src: a.word(q),
            };
            build::push(self.out, inst);
        }
        let _kept = q_end; // The loop's invariant reads this.
    }
}

/// The address of a later word.
fn past(addr: Addr, nth: u32) -> Addr
    requires { Reachable addr × (nth ≤ 1024) }
    ensures { result ≡ word_at addr nth }
{
    Addr {
        base: addr.base,
        index: addr.index,
        disp: addr.disp + 8 * nth as i32,
    }
}
