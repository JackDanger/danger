// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A search for the width of each row's lanes: no more bits than the rows after it need, or than it
//! can have.

pub mod signed;

ghost { from Rattle.machine.specs.Sizes use size, width };
ghost { from Rattle.mid.types use Operand };
ghost { from Rattle.vector.specs.Turns.Bounds use Filled, Most, Shapely, Small };
ghost { from Rattle.vector.specs.Turns.Roles use sum_at };
ghost { from Rattle.vector.specs.Sizes use RolesSized, WidthsSized };
ghost { from Rattle.vector.specs.View use Found, InTable, len_of, loop_of };
ghost {
  from Rattle.vector.specs.Widths use Extends, Offsets, Scales, SignTested, Tested, is_signed
};
ghost { from Rattle.vector.types use widths-Upper as Upper };
ghost { from Rattle.vector_theory.specs.Lemmas.Carrying.Rows use Precise };
ghost { from RattleLemmas.Widths use bits };

use crate::bounds::Bounds;
use crate::groups::{each, is_wider};
use crate::roles::handed::own_width;
use crate::roles::{Role, Roles};
use crate::rows::clamps::{Held, packing};
use crate::rows::{clamps, counted, divided, means, middle, zips};
use crate::sums::dots;
use crate::turn::{ROWS, Turn};
use machine::{Float, Size, Width};
use mid::{BinOp, Cond, Func, Inst, LaneSet, Operand, Reg, Test, ThreeOp, UnOp};
use mid_func::lanes;
use mid_func::operand::{is_imm, imm, reg};
use signed::{keeps_sign, of_difference, sar_width, signed_fit};
use support::word;

#[derive(Drop)]
pub struct Widths {
    /// The width at which the row works. A row that nothing needs has none.
    pub of: [Option<Width>; ROWS],
    /// The width of the lanes that the row is made from.
    pub natural: [Width; ROWS],
    pub widest: Width,
    pub narrowest: Width,
}

/// The narrowest lanes that hold the number.
pub fn fit(most: u64) -> Width
    ensures { most < 2 ^ bits (width result) }
{
    if most <= 0xff {
        Width::W8
    } else if most <= 0xffff {
        Width::W16
    } else if most <= 0xffff_ffff {
        Width::W32
    } else {
        Width::W64
    }
}

pub fn narrower(a: Width, b: Width) -> Width
    ensures {
        ((result ≡ a) × (bits (width a) ≤ bits (width b)))
        ⊎ ((result ≡ b) × (bits (width b) ≤ bits (width a)))
    }
{
    if is_wider(a, b) { b } else { a }
}

pub fn wider(a: Width, b: Width) -> Width
    ensures {
        ((result ≡ a) × (bits (width b) ≤ bits (width a)))
        ⊎ ((result ≡ b) × (bits (width a) ≤ bits (width b)))
    }
{
    if is_wider(a, b) { a } else { b }
}

pub fn of_float(f: Float) -> Width
    ensures { Precise f result }
{
    match f {
        Float::F32 => Width::W32,
        Float::F64 => Width::W64,
    }
}

pub fn is_signed(cond: Cond) -> bool
    ensures { result ≡ is_signed cond }
{
    cond == Cond::Slt || cond == Cond::Sle || cond == Cond::Sgt || cond == Cond::Sge
}

/// The narrowest lanes in which the test has its outcome, for operands of at most `most`.
fn of_test(cond: Cond, w: Width, most: u64, made: Width) -> Width
    ensures { Tested cond w most result }
{
    if is_signed(cond) && most > word::mask(w) / 2 {
        w
    } else {
        narrower(w, wider(fit(most), made))
    }
}

/// The lanes in which the turn's test on integers of at most `most` is made. `holds` is what
/// `signed_fit` gives of the operands.
pub fn of_ints(
    f: &Func,
    t: &Turn,
    b: &Bounds,
    cond: Cond,
    w: Width,
    lhs: Operand,
    rhs: Operand,
    most: u64,
    holds: Width,
    made: Width,
) -> Width
    requires {
        Found f.now t.now
        × Shapely b.now
        × Filled b.now f.now t.now
        × Extends f.now t.now b.now w lhs holds
        × Extends f.now t.now b.now w rhs holds
    }
    ensures {
        Tested cond w most result
        ⊎ Offsets f.now t.now b.now cond w lhs rhs result
        ⊎ (SignTested f.now t.now b.now cond w lhs rhs result × (result ≡ holds))
    }
{
    let mut plain = of_test(cond, w, most, made);
    if keeps_sign(cond) && !is_wider(made, holds) {
        plain = narrower(plain, holds);
    }
    match of_difference(f, t, b, cond, w, lhs, rhs) {
        Some(at) => narrower(plain, at),
        None => plain,
    }
}

/// The lanes for a shift of which few bits are read, unless it halves a sum.
fn of_middle(
    f: &Func,
    t: &Turn,
    b: &Bounds,
    set: &LaneSet,
    op: BinOp,
    s: Size,
    lhs: Operand,
    count: u64,
    w: Width,
) -> Option<Width>
    requires { Found f.now t.now × Shapely b.now × Filled b.now f.now t.now }
{
    if means::find(f, t, b, s, lhs, count).is_some() {
        if op == BinOp::Shr {
            return None;
        }
    }
    middle::find(f, t, b, set, op, s, lhs, count, w)
}

/// A shift right of `x * by`, where both have 16 bits, which the upper half of a product gives.
#[derive(Clone, Copy)]
pub struct Upper {
    pub x: Operand,
    pub by: Operand,
    pub rest: u64,
}

/// The shift right of `product` by `count`, if the upper half of a product of 16 bits gives it.
pub fn scaled(f: &Func, t: &Turn, b: &Bounds, product: Operand, count: u64) -> Option<Upper>
    requires { Found f.now t.now × Shapely b.now × Filled b.now f.now t.now }
    ensures { (u : Upper) → result ≡ Option.some u → Scales f.now t.now b.now product count u }
{
    let Operand::Reg { reg: r } = product else {
        return None;
    };
    let Inst::Bin {
        op: BinOp::Mul,
        lhs: x,
        rhs: y,
        ..
    } = t.row(f, t.writer(f, r)?)
    else {
        return None;
    };
    if b.of(f, t, x) > 0xffff
        || b.of(f, t, y) > 0xffff
        || b.of(f, t, product) <= 0xffff
        || count >= 32
    {
        return None;
    }
    if count >= 16 {
        let rest = count - 16;
        return Some(Upper { x, by: y, rest });
    }
    let Operand::Imm { bits } = y else {
        return None;
    };
    if bits > 0xffff {
        return None;
    }
    let by = bits << (16 - count);
    if by > 0xffff {
        return None;
    }
    Some(Upper {
        x,
        by: imm(by),
        rest: 0,
    })
}

impl Widths {
    pub fn new() -> Widths
        ensures { WidthsSized result }
    {
        Widths {
            of: [None; ROWS],
            natural: [Width::W8; ROWS],
            widest: Width::W8,
            narrowest: Width::W64,
        }
    }

    fn natural_of(&self, f: &Func, t: &Turn, a: Operand) -> Width
        requires { WidthsSized self.now × InTable f.now t.now }
    {
        if let Operand::Reg { reg } = a {
            if let Some(row) = t.writer(f, reg) {
                return self.natural[row];
            }
        }
        Width::W8
    }

    /// The lanes in which both sides of a test are made, up to those that use its mask. A number is
    /// made in any. A side that is made in wider lanes must be narrowed, so it asks for none.
    pub fn made_in(&self, f: &Func, t: &Turn, lhs: Operand, rhs: Operand, used: Width) -> Width
        requires { WidthsSized self.now × InTable f.now t.now }
    {
        let left = self.natural_of(f, t, lhs);
        if is_wider(left, used) {
            return Width::W8;
        }
        if is_imm(rhs) {
            left
        } else {
            narrower(left, self.natural_of(f, t, rhs))
        }
    }

    /// The lanes in which the turn's test is made.
    fn tested_at(&self, f: &Func, t: &Turn, b: &Bounds, test: Test, used: Width) -> Width
        requires {
            WidthsSized self.now × Found f.now t.now × Shapely b.now × Filled b.now f.now t.now
        }
    {
        match test {
            Test::Int { cond, w, lhs, rhs } => {
                let most = b.of(f, t, lhs) | b.of(f, t, rhs);
                let holds = signed_fit(f, t, b, w, lhs, rhs);
                let made = self.made_in(f, t, lhs, rhs, used);
                of_ints(f, t, b, cond, w, lhs, rhs, most, holds, made)
            }
            Test::Float { f: format, .. } => of_float(format),
        }
    }

    fn natural_row(&self, f: &Func, t: &Turn, b: &Bounds, row: usize) -> Width
        requires {
            WidthsSized self.now
            × Found f.now t.now
            × (row < len_of f.now t.now)
            × Shapely b.now
            × Filled b.now f.now t.now
        }
    {
        if t.carried(f, row).is_some() {
            return if b.most[row] == u64::MAX {
                Width::W8
            } else {
                fit(b.most[row])
            };
        }
        match t.row(f, row) {
            Inst::Load { w, .. } => w,
            Inst::Set { test, .. } => self.tested_at(f, t, b, test, Width::W8),
            Inst::Select {
                test,
                yes: Operand::Imm { .. },
                no: Operand::Imm { .. },
                ..
            } => self.tested_at(f, t, b, test, Width::W8),
            Inst::Move { src, .. } => self.natural_of(f, t, src),
            Inst::AssumeFits { src, .. } | Inst::Un { src, .. } | Inst::Sext { src, .. } => {
                self.natural_of(f, t, reg(src))
            }
            Inst::Zext { from, src, .. } => narrower(from, self.natural_of(f, t, reg(src))),
            Inst::Bin {
                op: BinOp::Shr,
                s,
                lhs,
                rhs,
                ..
            } if !is_imm(rhs) => {
                let holds = narrower(word::width_of(s), fit(b.of(f, t, lhs)));
                wider(holds, self.natural_of(f, t, rhs))
            }
            Inst::Bin { lhs, rhs, .. }
            | Inst::Select {
                yes: lhs,
                no: rhs,
                ..
            } => wider(self.natural_of(f, t, lhs), self.natural_of(f, t, rhs)),
            _ => Width::W8,
        }
    }

    /// The operand is needed at this width.
    fn ask(&mut self, f: &Func, t: &Turn, a: Operand, w: Width)
        requires { WidthsSized self.old × InTable f.now t.now }
        ensures { WidthsSized self.new }
    {
        self.widest = wider(self.widest, w);
        self.narrowest = narrower(self.narrowest, w);
        if let Operand::Reg { reg } = a {
            if let Some(row) = t.writer(f, reg) {
                self.of[row] = match self.of[row] {
                    Some(asked) => Some(wider(asked, w)),
                    None => Some(w),
                };
            }
        }
    }

    /// What a select needs of its operands, where it is one operation on lanes: they need their
    /// whole width, and lanes held to a range may come out narrower.
    fn held(&mut self, f: &Func, t: &Turn, set: &LaneSet, held: Held, need: Width) -> Width
        requires { WidthsSized self.old × InTable f.now t.now }
        ensures { WidthsSized self.new }
    {
        match held {
            Held::Within { x, w, low, high } => {
                self.ask(f, t, x, w);
                let at = packing::packed_width(set, w, low, high, need);
                self.narrowest = narrower(self.narrowest, at);
                at
            }
            Held::Magnitude { x, w } => {
                self.ask(f, t, x, w);
                w
            }
            Held::AddClamped { x, y, w }
            | Held::SubClamped { x, y, w }
            | Held::Signed { x, y, w, .. } => {
                self.ask(f, t, x, w);
                self.ask(f, t, y, w);
                w
            }
        }
    }

    fn ask_test(&mut self, f: &Func, t: &Turn, b: &Bounds, test: Test, used: Width)
        requires {
            WidthsSized self.old × Found f.now t.now × Shapely b.now × Filled b.now f.now t.now
        }
        ensures { WidthsSized self.new }
    {
        let at = self.tested_at(f, t, b, test, used);
        match test {
            Test::Int { lhs, rhs, .. } => {
                self.ask(f, t, lhs, at);
                self.ask(f, t, rhs, at);
            }
            Test::Float { lhs, rhs, .. } => {
                self.ask(f, t, reg(lhs), at);
                self.ask(f, t, reg(rhs), at);
            }
        }
    }

    fn bin(&mut self, f: &Func, t: &Turn, b: &Bounds, set: &LaneSet, inst: Inst, w: Width) -> Width
        requires {
            WidthsSized self.old × Found f.now t.now × Shapely b.now × Filled b.now f.now t.now
        }
        ensures { WidthsSized self.new }
    {
        let Inst::Bin {
            op,
            s,
            lhs,
            rhs,
            ..
        } = inst
        else {
            return w;
        };
        let mut at = narrower(w, word::width_of(s));
        if let Operand::Imm { bits } = rhs {
            if let Some(reach) = of_middle(f, t, b, set, op, s, lhs, bits, at) {
                self.ask(f, t, lhs, reach);
                return at;
            }
            if op == BinOp::Shr {
                if let Some(found) = scaled(f, t, b, lhs, bits) {
                    self.ask(f, t, found.x, Width::W16);
                    self.ask(f, t, found.by, Width::W16);
                    return Width::W16;
                }
                if let Some(found) = means::find(f, t, b, s, lhs, bits) {
                    self.ask(f, t, found.of.x, found.w);
                    self.ask(f, t, found.of.y, found.w);
                    return found.w;
                }
                at = narrower(word::width_of(s), wider(at, fit(b.of(f, t, lhs))));
            }
            if op == BinOp::Sar {
                let whole = word::width_of(s);
                let holds = wider(at, signed_fit(f, t, b, whole, lhs, lhs));
                at = sar_width(set, whole, holds, bits);
            }
            if op == BinOp::Rol {
                at = word::width_of(s);
            }
        }
        if let Operand::Reg { .. } = rhs {
            if op == BinOp::Shr {
                at = narrower(word::width_of(s), wider(at, fit(b.of(f, t, lhs))));
            }
            if op == BinOp::Sar {
                at = wider(at, signed_fit(f, t, b, word::width_of(s), lhs, lhs));
            }
            if op == BinOp::Shl || op == BinOp::Shr || op == BinOp::Sar {
                at = wider(at, Width::W16);
            }
        }
        if op == BinOp::Mul {
            if let Some(half) = dots::long_product(f, t, b, set, at, lhs, rhs) {
                self.ask(f, t, lhs, half);
                self.ask(f, t, rhs, half);
                self.widest = wider(self.widest, at);
                return at;
            }
        }
        if op == BinOp::Mul && at == Width::W8 && !lanes::has(set, each(op), at) {
            at = Width::W16;
        }
        self.ask(f, t, lhs, at);
        self.ask(f, t, rhs, at);
        at
    }

    /// Asks for a float of the other format, and returns the width of `to`.
    fn float_cast(&mut self, f: &Func, t: &Turn, to: Float, src: Reg) -> Width
        requires { WidthsSized self.old × Found f.now t.now }
        ensures { WidthsSized self.new }
    {
        let from = if to == Float::F32 {
            Width::W64
        } else {
            Width::W32
        };
        self.ask(f, t, reg(src), from);
        self.widest = Width::W64;
        of_float(to)
    }

    /// Asks for what the row reads, and returns the width at which it works.
    fn lane(
        &mut self,
        f: &Func,
        t: &Turn,
        b: &Bounds,
        set: &LaneSet,
        row: usize,
        need: Width,
    ) -> Width
        requires {
            WidthsSized self.old
            × Found f.now t.now
            × Shapely b.now
            × Filled b.now f.now t.now
            × (row < len_of f.now t.now)
        }
        ensures { WidthsSized self.new }
    {
        let inst = t.row(f, row);
        let w = narrower(need, wider(fit(b.most[row]), self.natural[row]));
        if t.carried(f, row).is_some() {
            return fit(b.most[row]);
        }
        match inst {
            Inst::Move { src, .. } => self.ask(f, t, src, w),
            Inst::Un {
                op: UnOp::SwapBytes,
                s,
                src,
                ..
            } => {
                self.ask(f, t, reg(src), word::width_of(s));
                return word::width_of(s);
            }
            Inst::Un {
                op: UnOp::CountOnes,
                s,
                src,
                ..
            } => {
                let at = counted::width_for(s, b.of(f, t, reg(src)));
                self.ask(f, t, reg(src), at);
                return at;
            }
            Inst::AssumeFits { src, .. } | Inst::Un { src, .. } => self.ask(f, t, reg(src), w),
            Inst::Zext { from, src, .. } | Inst::Sext { from, src, .. } => {
                self.ask(f, t, reg(src), narrower(w, from))
            }
            Inst::Bin { .. } => return self.bin(f, t, b, set, inst, w),
            Inst::Div {
                op,
                s,
                lhs,
                rhs,
                ..
            } => {
                let holds = signed_fit(f, t, b, word::width_of(s), lhs, lhs);
                let at = divided::width_for(op, s, b.of(f, t, lhs), holds, w, rhs);
                self.ask(f, t, lhs, at);
                return at;
            }
            Inst::FloatToFloat { to, src, .. } => return self.float_cast(f, t, to, src),
            Inst::FloatToInt { f: format, src, .. } => {
                self.ask(f, t, reg(src), of_float(format));
                return Width::W32;
            }
            Inst::IntToFloat {
                f: Float::F64,
                src,
                ..
            } => {
                self.ask(f, t, reg(src), Width::W32);
                self.widest = Width::W64;
                return Width::W64;
            }
            Inst::Set { test, .. } => self.ask_test(f, t, b, test, Width::W8),
            Inst::Select { test, yes, no, .. } => {
                if let Some(held) = clamps::find(f, t, set, test, yes, no) {
                    return self.held(f, t, set, held, w);
                }
                self.ask_test(f, t, b, test, w);
                self.ask(f, t, yes, w);
                self.ask(f, t, no, w);
            }
            Inst::FloatBin {
                f: format,
                lhs,
                rhs,
                ..
            } => {
                self.ask(f, t, reg(lhs), of_float(format));
                self.ask(f, t, reg(rhs), of_float(format));
                return of_float(format);
            }
            Inst::Lanes {
                op,
                w,
                lhs,
                rhs,
                ..
            } => {
                let joins = zips::halves(op, w).is_some() || need == Width::W64;
                let own = if joins { Width::W64 } else { w };
                self.ask(f, t, lhs, own);
                self.ask(f, t, rhs, own);
                return own;
            }
            Inst::FloatNeg { f: format, src, .. } | Inst::IntToFloat { f: format, src, .. } => {
                self.ask(f, t, reg(src), of_float(format));
                return of_float(format);
            }
            Inst::Three {
                op: ThreeOp::Fma { f: format },
                a,
                b,
                c,
                ..
            } => {
                self.ask(f, t, reg(a), of_float(format));
                self.ask(f, t, reg(b), of_float(format));
                self.ask(f, t, reg(c), of_float(format));
                return of_float(format);
            }
            Inst::Load { w: whole, dst, .. } => {
                self.ask(f, t, reg(dst), whole);
                return whole;
            }
            _ => {}
        }
        w
    }

    /// A row that adds to a sum needs its part, with as many bits as it or the sum can have, or,
    /// for a product that `dots` takes, its two factors in 16 bits.
    fn sum(
        &mut self,
        f: &Func,
        t: &Turn,
        r: &Roles,
        b: &Bounds,
        set: &LaneSet,
        row: usize,
        nth: usize,
    )
        requires {
            WidthsSized self.old
            × Found f.now t.now
            × Shapely b.now
            × Filled b.now f.now t.now
            × RolesSized r.now
            × (row < len_of f.now t.now)
            × (nth < 8)
        }
        ensures { WidthsSized self.new }
    {
        match t.row(f, row) {
            Inst::Move { dst, src } => {
                if let Some(own) = r.latest(dst) {
                    let w = own_width(f, t, r, r.sums[own].tip);
                    self.ask(f, t, src, w);
                    self.of[row] = Some(w);
                }
            }
            Inst::Bin { op, lhs, rhs, .. } => {
                let part = part_of(f, t, r, lhs, rhs);
                let mut least = wider(fit(b.of(f, t, part)), self.natural_of(f, t, part));
                if r.is_guarded[row] {
                    least = wider(least, self.natural[row]);
                }
                let w = narrower(least, word::width_of(of_sum(f, t, r, b, nth)));
                if let Some(two) = dots::pair(f, t, b, set, part) {
                    if op == BinOp::Add && w == Width::W32 && of_sum(f, t, r, b, nth) == Size::S32 {
                        self.ask(f, t, two.x, Width::W16);
                        self.ask(f, t, two.y, Width::W16);
                        self.of[row] = Some(w);
                        return;
                    }
                }
                self.ask(f, t, part, w);
                self.of[row] = Some(w);
            }
            Inst::Select { test, yes, no, .. } => {
                let part = part_of(f, t, r, yes, no);
                if let Role::Sum { .. } = r.role(f, t, part) {
                    let used = self.natural_of(f, t, part);
                    self.ask_test(f, t, b, test, used);
                    let at = self.tested_at(f, t, b, test, used);
                    self.guard(f, t, part, at);
                } else if let Test::Int { w, .. } = test {
                    self.ask(f, t, part, w);
                    self.of[row] = Some(w);
                }
            }
            _ => {}
        }
    }

    /// A part that a test of words guards stays in words: masks of words are dear to narrow.
    fn guard(&mut self, f: &Func, t: &Turn, added: Operand, tested: Width)
        requires { WidthsSized self.old × InTable f.now t.now }
        ensures { WidthsSized self.new }
    {
        let Operand::Reg { reg } = added else {
            return;
        };
        if let Some(row) = t.writer(f, reg) {
            self.natural[row] = if tested == Width::W64 {
                tested
            } else {
                Width::W8
            };
        }
    }

    /// The widest lanes on which the turn works: words that are only pairs of halves don't count.
    pub fn working(&self, f: &Func, t: &Turn) -> Width
        requires { InTable f.now t.now × WidthsSized self.now }
    {
        if self.widest != Width::W64 || self.narrowest != Width::W32 {
            return self.widest;
        }
        for row in 0..t.len() {
            if let Some(Width::W64) = self.of[row] {
                if !moves_halves(t.row(f, row)) {
                    return self.widest;
                }
            }
        }
        Width::W32
    }

    pub fn fill(&mut self, f: &Func, t: &Turn, r: &Roles, b: &Bounds, set: &LaneSet)
        requires {
            WidthsSized self.old
            × Found f.now t.now
            × Shapely b.now
            × Filled b.now f.now t.now
            × RolesSized r.now
        }
        ensures { WidthsSized self.new }
    {
        self.widest = Width::W8;
        self.narrowest = Width::W64;
        for row in 0..t.len() {
            self.of[row] = None;
            self.natural[row] = self.natural_row(f, t, b, row);
        }
        let mut row = t.len();
        while row > 0 {
            row -= 1;
            if let Inst::Store { w, src, .. } = t.row(f, row) {
                self.ask(f, t, src, w);
                self.of[row] = Some(w);
            } else if let Role::Sum { nth, .. } = r.of[row] {
                self.sum(f, t, r, b, set, row, nth);
            } else if let Role::Lane = r.of[row] {
                if let Some(need) = self.of[row] {
                    self.of[row] = Some(self.lane(f, t, b, set, row, need));
                }
            }
        }
    }
}

/// Whether the line only moves a word, or takes its halves apart or together.
fn moves_halves(inst: Inst) -> bool {
    match inst {
        Inst::Load { .. } | Inst::Store { .. } | Inst::Move { .. } => true,
        Inst::Bin {
            op: BinOp::Shl | BinOp::Shr,
            rhs: Operand::Imm { bits: 32 },
            ..
        } => true,
        Inst::Bin { op: BinOp::Or, .. } => true,
        _ => false,
    }
}

/// The size that holds a sum when a turn ends.
pub fn of_sum(f: &Func, t: &Turn, r: &Roles, b: &Bounds, nth: usize) -> Size
    requires {
        Found f.now t.now × Shapely b.now × Filled b.now f.now t.now × RolesSized r.now × (nth < 8)
    }
    ensures {
        Most
          (loop_of f.now t.now)
          (Small b.now)
          (Operand.Reg (sum_at r.now nth).tip)
          (2 ^ bits (size result) - 1)
    }
{
    if b.of(f, t, reg(r.sums[nth].tip)) <= 0xffff_ffff {
        Size::S32
    } else {
        Size::S64
    }
}

/// Of two operands, the one that is added to the sum.
pub fn part_of(f: &Func, t: &Turn, r: &Roles, a: Operand, b: Operand) -> Operand
    requires { InTable f.now t.now }
    ensures { (result ≡ a) ⊎ (result ≡ b) }
{
    match r.role(f, t, a) {
        Role::Sum { .. } => b,
        _ => a,
    }
}
