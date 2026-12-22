// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a register holds, as a sum of what a few registers held before some rows.

ghost { from Rattle.machine.types use Size };
ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid.specs.Shape use Shaped, Within as InTable };
ghost { from Rattle.mid.types use BinOp, Inst, UnOp };
ghost { from Rattle.mid_func.specs.Filled use Room };
ghost {
  from Rattle.vector.specs.Chains use
    AsStride, Back, BackRows, Equals, Factor, Joined, OnlyStride, PartBack, Past, Produced, Rowy,
    Scaled, ScaledBy, StrideBack, WithPart, Written, sum_of
};
ghost { from RattleLemmas.Widths use of_ℤ as of_z, w64 };

use crate::chain::writes;
use crate::roles::scaled;
use ids::Run;
use machine::Size;
use mid::{Addr, Base, BinOp, Func, Index, Inst, Operand, Reg, UnOp};
use mid_func::operand::{imm, reg, same};
use mid_func::regs::Regs;
use support::word;

/// What the operand holds, `times` over.
#[derive(Clone, Copy)]
pub struct Part {
    pub of: Operand,
    pub times: u64,
}

/// The part and `more`, as many times as `by` holds, or with `high` the upper word of that product.
#[derive(Clone, Copy)]
pub struct Stride {
    pub part: Part,
    pub more: u64,
    pub by: Operand,
    pub high: bool,
}

/// The two parts, the stride and `by`, added as words are.
#[derive(Clone, Copy)]
pub struct Sum {
    pub first: Part,
    pub second: Part,
    pub stride: Stride,
    pub by: u64,
}

/// What a turn adds: `by`, as many times as `per` holds, and `plus`.
#[derive(Clone, Copy)]
pub struct Step {
    pub by: u64,
    pub per: Operand,
    pub plus: u64,
}

impl Step {
    pub fn is_none(self) -> bool
        ensures { result ≡ true → (self.by ≡ 0) × (self.plus ≡ 0) }
    {
        if self.by != 0 {
            return false;
        }
        self.plus == 0
    }
}

const NOTHING: Part = Part {
    of: Operand::Imm { bits: 0 },
    times: 0,
};

const NO_STRIDE: Stride = Stride {
    part: NOTHING,
    more: 0,
    by: Operand::Imm { bits: 0 },
    high: false,
};

pub const ONCE: Operand = Operand::Imm { bits: 1 };

fn once(of: Operand) -> Part
    ensures { result ≡ (sum_of of).first }
{
    Part { of, times: 1 }
}

/// The operand alone.
pub fn of(a: Operand) -> Sum
    ensures { result ≡ sum_of a }
{
    Sum {
        first: Part { of: a, times: 1 },
        second: NOTHING,
        stride: NO_STRIDE,
        by: 0,
    }
}

/// The register that a row writes, and what it writes there.
#[derive(Clone, Copy)]
pub struct Linear {
    pub dst: Reg,
    pub sum: Sum,
}

pub fn disp_of(addr: Addr) -> u64
    ensures { result ≡ of_z w64 addr.disp }
{
    word::unsigned(addr.disp as i64)
}

fn of_address(dst: Reg, addr: Addr) -> Option<Linear>
    ensures { Written (Inst.Lea dst addr) result }
{
    let Base::Reg { reg: base } = addr.base else {
        return None;
    };
    let second = match addr.index {
        Index::None => NOTHING,
        Index::Scaled { reg: index, scale } => Part {
            of: reg(index),
            times: scaled(scale),
        },
    };
    let sum = Sum {
        first: once(reg(base)),
        second,
        stride: NO_STRIDE,
        by: disp_of(addr),
    };
    Some(Linear { dst, sum })
}

fn of_words(op: BinOp, dst: Reg, lhs: Operand, rhs: Operand) -> Option<Linear>
    ensures { Written (Inst.Bin op Size.S64 dst lhs rhs) result }
{
    let (times, second, by) = match (op, rhs) {
        (BinOp::Add, Operand::Imm { bits }) => (1, NOTHING, bits),
        (BinOp::Add, Operand::Reg { .. }) => (1, once(rhs), 0),
        (BinOp::Sub, _) => (
            1,
            Part {
                of: rhs,
                times: u64::MAX,
            },
            0,
        ),
        (BinOp::Mul, Operand::Imm { bits }) => (bits, NOTHING, 0),
        (BinOp::Shl, Operand::Imm { bits }) if bits < 32 => (1 << bits, NOTHING, 0),
        _ => return None,
    };
    let sum = Sum {
        first: Part { of: lhs, times },
        second,
        stride: NO_STRIDE,
        by,
    };
    Some(Linear { dst, sum })
}

fn of_complement(dst: Reg, src: Reg) -> Linear
    ensures { Written (Inst.Un UnOp.Not Size.S64 dst src) (Some result) }
{
    let sum = Sum {
        first: Part {
            of: reg(src),
            times: u64::MAX,
        },
        second: NOTHING,
        stride: NO_STRIDE,
        by: u64::MAX,
    };
    Linear { dst, sum }
}

/// The product of two registers, of which `by` is to stay as it is.
fn of_product(dst: Reg, of: Operand, by: Operand, high: bool) -> Linear
    ensures { Produced dst of by high result }
{
    let stride = Stride {
        part: Part { of, times: 1 },
        more: 0,
        by,
        high,
    };
    let sum = Sum {
        first: NOTHING,
        second: NOTHING,
        stride,
        by: 0,
    };
    Linear { dst, sum }
}

/// The top bits of a word are the upper word of its product with a power of two.
fn of_top_bits(dst: Reg, lhs: Operand, rhs: Operand) -> Option<Linear>
    ensures { Written (Inst.Bin BinOp.Shr Size.S64 dst lhs rhs) result }
{
    match rhs {
        Operand::Imm { bits } if 32 < bits && bits < 64 => {
            Some(of_product(dst, lhs, imm(1 << (64 - bits)), true))
        }
        _ => None,
    }
}

fn of_factors(op: BinOp, dst: Reg, lhs: Operand, rhs: Operand, turned: bool) -> Option<Linear>
    ensures { Written (Inst.Bin op Size.S64 dst lhs rhs) result }
{
    let high = match op {
        BinOp::Mul => false,
        BinOp::MulHigh => true,
        BinOp::Shr => return of_top_bits(dst, lhs, rhs),
        _ => return None,
    };
    if turned {
        Some(of_product(dst, rhs, lhs, high))
    } else {
        Some(of_product(dst, lhs, rhs, high))
    }
}

/// The row as a sum, if it is one. A product's stride is its right side, or with `turned` its left.
fn linear(inst: &Inst, turned: bool) -> Option<Linear>
    ensures { Written inst.now result }
{
    match *inst {
        Inst::Move { dst, src } => Some(Linear { dst, sum: of(src) }),
        Inst::AssumeFits { dst, src, .. } => Some(Linear {
            dst,
            sum: of(reg(src)),
        }),
        Inst::Lea { dst, addr } => of_address(dst, addr),
        Inst::Un {
            op: UnOp::Not,
            s: Size::S64,
            dst,
            src,
        } => Some(of_complement(dst, src)),
        Inst::Bin {
            op,
            s: Size::S64,
            dst,
            lhs,
            rhs,
        } => match of_words(op, dst, lhs, rhs) {
            None => of_factors(op, dst, lhs, rhs, turned),
            found => found,
        },
        _ => None,
    }
}

impl Part {
    fn times(self, times: u64) -> Part
        ensures { (result.of ≡ self.of) × (result.times ≡ self.times * times % 2 ^ 64) }
    {
        Part {
            of: self.of,
            times: word::mul(self.times, times),
        }
    }

    fn and(self, more: u64) -> Part
        ensures { (result.of ≡ self.of) × (result.times ≡ (self.times + more) % 2 ^ 64) }
    {
        Part {
            of: self.of,
            times: word::add(self.times, more),
        }
    }

    fn is(self, other: Part) -> bool
        ensures { result ≡ true → self ≡ other }
    {
        if !same(self.of, other.of) {
            return false;
        }
        self.times == other.times
    }
}

impl Stride {
    fn is_none(self) -> bool
        ensures { result ≡ true → (self.part.times ≡ 0) × (self.more ≡ 0) }
    {
        if self.part.times != 0 {
            return false;
        }
        self.more == 0
    }
}

impl Sum {
    fn times(self, times: u64) -> Sum
        requires { self.stride.high ≡ false }
        ensures { Scaled self times result }
    {
        let stride = Stride {
            part: self.stride.part.times(times),
            more: word::mul(self.stride.more, times),
            by: self.stride.by,
            high: false,
        };
        Sum {
            first: self.first.times(times),
            second: self.second.times(times),
            stride,
            by: word::mul(self.by, times),
        }
    }

    fn turned(self) -> Sum
        ensures { Equals self result }
    {
        Sum {
            first: self.second,
            second: self.first,
            ..self
        }
    }

    fn has_stride_of(self, other: Sum) -> bool
        ensures {
            result ≡ true
            → (self.stride.part ≡ other.stride.part)
              × (self.stride.by ≡ other.stride.by)
              × (self.stride.high ≡ other.stride.high)
        }
    {
        if !self.stride.part.is(other.stride.part) || !same(self.stride.by, other.stride.by) {
            return false;
        }
        self.stride.high == other.stride.high
    }

    /// What `past` gives where this sum has its second part more often.
    fn past_by_part(self, other: Sum) -> Option<Step>
        ensures { Past self other result }
    {
        if !self.first.is(other.first) || !self.has_stride_of(other) {
            return None;
        }
        if self.stride.more != other.stride.more {
            return None;
        }
        if other.second.times != 0 && !same(self.second.of, other.second.of) {
            return None;
        }
        Some(Step {
            by: word::sub(self.second.times, other.second.times),
            per: self.second.of,
            plus: word::sub(self.by, other.by),
        })
    }

    /// What `past` gives where they have the same parts.
    fn past_by_stride(self, other: Sum) -> Option<Step>
        requires { (self.first ≡ other.first) × (self.second ≡ other.second) }
        ensures { Past self other result }
    {
        let plus = word::sub(self.by, other.by);
        let per = self.stride.by;
        if !self.has_stride_of(other) {
            if !other.stride.is_none() || self.stride.part.times != 0 || self.stride.high {
                return None;
            }
            let by = self.stride.more;
            return Some(Step { by, per, plus });
        }
        if self.stride.more == other.stride.more {
            return Some(Step {
                by: plus,
                per: ONCE,
                plus: 0,
            });
        }
        if self.stride.high {
            return None;
        }
        let by = word::sub(self.stride.more, other.stride.more);
        Some(Step { by, per, plus })
    }

    fn past_in_order(self, other: Sum) -> Option<Step>
        ensures { Past self other result }
    {
        if self.first.is(other.first) && self.second.is(other.second) {
            self.past_by_stride(other)
        } else {
            self.past_by_part(other)
        }
    }

    /// How much more this sum is than the other, if that is a step.
    pub fn past(self, other: Sum) -> Option<Step>
        ensures { Past self other result }
    {
        if let Some(step) = self.past_in_order(other) {
            return Some(step);
        }
        if let Some(step) = self.turned().past_in_order(other) {
            return Some(step);
        }
        self.turned().past_in_order(other.turned())
    }

    /// The first factor, if the sum is the upper word of a product alone.
    pub fn factor(self) -> Option<Sum>
        ensures { Factor self result }
    {
        if !self.stride.high || self.first.times != 0 || self.second.times != 0 || self.by != 0 {
            return None;
        }
        Some(Sum {
            first: self.stride.part,
            second: NOTHING,
            stride: NO_STRIDE,
            by: self.stride.more,
        })
    }

    /// Whether the sum is a number up to `most`.
    pub fn is_within(self, most: u64) -> bool {
        let Operand::Imm { bits } = self.first.of else {
            return false;
        };
        let number = word::add(word::mul(bits, self.first.times), self.by);
        self.second.times == 0 && self.stride.is_none() && number <= most
    }

    /// Whether the sum is the number 0.
    pub fn is_zero(self) -> bool {
        let parts = same(self.first.of, imm(0)) && self.second.times == 0;
        parts && self.stride.is_none() && self.by == 0
    }
}

/// The upper word of a product is taken once or not at all.
fn scaled_by(sum: Sum, times: u64) -> Option<Sum>
    ensures { ScaledBy sum times result }
{
    if times == 1 {
        Some(sum)
    } else if sum.stride.high {
        None
    } else {
        Some(sum.times(times))
    }
}

/// What the part comes to after the row, by what held before it.
fn part_back(f: &Func, inst: &Inst, turned: bool, after: Part, list: &mut Regs) -> Option<Sum>
    requires { Rowy f.now inst.now × Room list.old }
    ensures { Room list.new × PartBack f.now inst.now after result }
{
    if let Some(row) = linear(inst, turned) {
        if same(after.of, reg(row.dst)) {
            return scaled_by(row.sum, after.times);
        }
    }
    if writes(f, inst, after.of, list) {
        return None;
    }
    Some(Sum {
        first: after,
        second: NOTHING,
        stride: NO_STRIDE,
        by: 0,
    })
}

/// The same for a stride, whose part has to stay one part.
fn stride_back(f: &Func, inst: &Inst, after: Stride, list: &mut Regs) -> Option<Stride>
    requires { Rowy f.now inst.now × Room list.old }
    ensures { Room list.new × StrideBack f.now inst.now after result }
{
    let part = part_back(f, inst, false, after.part, list)?;
    if writes(f, inst, after.by, list) || part.second.times != 0 || !part.stride.is_none() {
        return None;
    }
    Some(Stride {
        part: part.first,
        more: word::add(part.by, after.more),
        by: after.by,
        high: after.high,
    })
}

/// The one of three strides that counts.
fn only_stride(a: Stride, b: Stride, c: Stride) -> Option<Stride>
    ensures { OnlyStride a b c result }
{
    if a.is_none() && b.is_none() {
        return Some(c);
    }
    if !c.is_none() {
        return None;
    }
    if a.is_none() {
        Some(b)
    } else if b.is_none() {
        Some(a)
    } else {
        None
    }
}

/// The part as a stride, whose register is to stay as it is.
fn as_stride(part: Part) -> Stride
    ensures { AsStride part result }
{
    Stride {
        part: NOTHING,
        more: part.times,
        by: part.of,
        high: false,
    }
}

/// The sum and the part, if the sum has room. A third part takes the stride's place: the new one,
/// or with `turned` the second.
fn with_part(sum: Sum, part: Part, turned: bool) -> Option<Sum>
    ensures { WithPart sum part result }
{
    if part.times == 0 {
        return Some(sum);
    }
    if sum.first.times == 0 {
        return Some(Sum { first: part, ..sum });
    }
    if same(sum.first.of, part.of) {
        let first = sum.first.and(part.times);
        return Some(Sum { first, ..sum });
    }
    if sum.second.times == 0 {
        return Some(Sum {
            second: part,
            ..sum
        });
    }
    if same(sum.second.of, part.of) {
        let second = sum.second.and(part.times);
        return Some(Sum { second, ..sum });
    }
    if !sum.stride.is_none() {
        return None;
    }
    if turned {
        let stride = as_stride(sum.second);
        let second = part;
        return Some(Sum {
            second,
            stride,
            ..sum
        });
    }
    let stride = as_stride(part);
    Some(Sum { stride, ..sum })
}

/// Both sums, the stride and `by`, if two parts and one stride hold them.
fn joined(a: Sum, b: Sum, stride: Stride, by: u64, turned: bool) -> Option<Sum>
    ensures { Joined a b stride by result }
{
    let start = Sum {
        first: a.first,
        second: NOTHING,
        stride: only_stride(a.stride, b.stride, stride)?,
        by: word::add(word::add(a.by, b.by), by),
    };
    let two = with_part(start, a.second, turned)?;
    let three = with_part(two, b.first, turned)?;
    with_part(three, b.second, turned)
}

/// The sum before the row, from the sum after it.
fn back_over(f: &Func, inst: &Inst, turned: bool, after: Sum, list: &mut Regs) -> Option<Sum>
    requires { Rowy f.now inst.now × Room list.old }
    ensures { Room list.new × Back f.now inst.now after result }
{
    let first = part_back(f, inst, turned, after.first, list)?;
    let second = part_back(f, inst, turned, after.second, list)?;
    let stride = stride_back(f, inst, after.stride, list)?;
    joined(first, second, stride, after.by, turned)
}

pub fn back_over_rows(
    f: &Func,
    insts: Run,
    turned: bool,
    after: Sum,
    list: &mut Regs,
) -> Option<Sum>
    requires { Sized f.now × Shaped f.now × InTable insts f.now.ninsts × Room list.old }
    ensures { Room list.new × BackRows f.now insts after result }
{
    let mut sum = after;
    let mut row = insts.first + insts.len;
    while row > insts.first {
        row -= 1;
        sum = back_over(f, &f.insts[row as usize], turned, sum, list)?;
    }
    Some(sum)
}
