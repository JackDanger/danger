// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The most that each row of a turn can give.

pub mod distance;
mod mixes;

ghost { from Rattle.machine.specs.Sizes use width };
ghost { from Rattle.mid.specs.Shape use Shaped };
ghost { from Rattle.simplify_theory.specs.Uses use All, of_test };
ghost {
  from Rattle.vector.specs.Turns.Bounds use
    Always, BinMost, DivMost, Filled, FilledTo, HandedMost, Hands, Known, Listed, ListedIn, Most,
    OwnMost, Readable, Rolled, RowMost, SameListed, Settled, Shapely, Small, TakesTip, UnMost,
    float_most
};
ghost { from Rattle.vector.specs.Lanes.Distance use Distant, PicksAtMost };
ghost { from Rattle.vector.specs.Turns.Roles use Wf };
ghost { from Rattle.vector.specs.View use Found, InTable, len_of, loop_of, rows_of };
ghost { from Rattle.vector_theory.specs.Turns use Orderly };
ghost { from RattleLemmas.Tests use Passes as T };
ghost { from RattleLemmas.Widths use bits };

use crate::roles::handed::own_width;
use crate::roles::{Fold, Role, Roles, SUMS, Sum};
use crate::rows::clamps::{self, Held};
use crate::turn::{ROWS, Turn, written};
use distance::Two;
use expand::sites::Lines;
use machine::{Float, Size, Width};
use mid::{BinOp, DivOp, Func, Inst, Operand, Reg, Test, ThreeOp, UnOp};
use mid_func::operand::{reg, same};
use support::word;

#[derive(Drop)]
pub struct Bounds {
    pub most: [u64; ROWS],
    /// The listed registers, which the turn does not write, are at most this: a test shows it.
    pub kept: u64,
    pub listed: [Reg; LISTED],
    pub nlisted: usize,
    pub handed: [Handed; SUMS],
    pub nhanded: usize,
}

/// Each turn leaves at most `most` in `phi`, which `tip` gives it, and a test shows it of the
/// first.
#[derive(Clone, Copy)]
pub struct Handed {
    pub phi: Reg,
    pub tip: Reg,
    pub most: u64,
}

/// Each register taken to be small costs a test before the wide loop.
pub const LISTED: usize = 4;

/// The most of the width if `most` lies within it, and else the most of a word.
fn capped(most: u64, w: Width) -> u64
    ensures {
        (result ≡ 2 ^ 64 - 1)
        ⊎ ((most ≤ 2 ^ bits (width w) - 1) × (result ≡ 2 ^ bits (width w) - 1))
    }
{
    if most <= word::mask(w) {
        word::mask(w)
    } else {
        u64::MAX
    }
}

fn of_bin(op: BinOp, s: Size, a: u64, b: u64, rhs: Operand) -> u64
    ensures { BinMost op s a b rhs result }
{
    let all = word::mask(word::width_of(s));
    let most = match op {
        BinOp::Add => a.saturating_add(b),
        BinOp::Mul => a.saturating_mul(b),
        BinOp::And => a.min(b),
        BinOp::Or | BinOp::Xor => word::ones_to(a | b),
        BinOp::Shr | BinOp::Shl => match rhs {
            Operand::Imm { bits } if bits < 32 && op == BinOp::Shr => a.min(all) >> bits,
            Operand::Imm { bits } if bits < 32 => a.saturating_mul(1 << bits),
            _ => all,
        },
        _ => all,
    };
    most.min(all)
}

/// Whether a row of the turn reads `phi`, and each turn leaves the sum's tip in it.
pub fn takes_tip(f: &Func, t: &Turn, sum: Sum) -> bool
    requires { Found f.now t.now }
    ensures { T result → TakesTip f.now t.now sum.prior sum.tip sum.phi }
{
    let Some(row) = t.writer(f, sum.prior) else {
        return false;
    };
    let Some(phi) = t.carried(f, row) else {
        return false;
    };
    phi.id == sum.phi.id && same(t.origin(f, reg(sum.phi)), reg(sum.tip))
}

/// The most that the row gives, whatever it reads.
fn own_most(f: &Func, t: &Turn, row: usize) -> u64
    requires { InTable f.now t.now × (row < len_of f.now t.now) }
    ensures { OwnMost f.now t.now row result }
{
    match t.row(f, row) {
        Inst::Load { w, .. } => word::mask(w),
        Inst::Zext { from, .. } => word::mask(from),
        Inst::Bin { op, s, rhs, .. } => of_bin(op, s, u64::MAX, u64::MAX, rhs),
        Inst::Un { op, s, .. } => of_un(op, s),
        Inst::Sext { to, .. } => word::mask(word::width_of(to)),
        _ => u64::MAX,
    }
}

fn of_un(op: UnOp, s: Size) -> u64
    ensures { UnMost op s result }
{
    match op {
        UnOp::LeadingZeros | UnOp::TrailingZeros | UnOp::CountOnes => 64,
        UnOp::Not | UnOp::Reciprocal | UnOp::SwapBytes | UnOp::Prefetch => {
            word::mask(word::width_of(s))
        }
    }
}

/// The most that a float's word can be.
fn of_float(f: Float) -> u64
    ensures { result ≡ float_most f }
{
    match f {
        Float::F32 => 0xffff_ffff,
        Float::F64 => u64::MAX,
    }
}

/// The most that the register can be, by the rows that stop the run unless it fits.
fn assumed(f: &Func, t: &Turn, r: Reg) -> u64
    requires { InTable f.now t.now }
    ensures { Always (loop_of f.now t.now) r result }
{
    let mut most = u64::MAX;
    for row in 0..t.len() {
        if let Inst::AssumeFits { w, src, .. } = t.row(f, row) {
            if src.id == r.id {
                most = most.min(word::mask(w));
            }
        }
    }
    most
}

fn shifts_product(f: &Func, t: &Turn) -> bool
    requires { InTable f.now t.now }
{
    for row in 0..t.len() {
        if let Inst::Bin {
            op: BinOp::Shr,
            lhs: Operand::Reg { reg },
            rhs: Operand::Imm { bits: 16..=31 },
            ..
        } = t.row(f, row)
        {
            if let Some(at) = t.writer(f, reg) {
                if let Inst::Bin { op: BinOp::Mul, .. } = t.row(f, at) {
                    return true;
                }
            }
        }
    }
    false
}

fn is_half(f: &Func, lines: &Lines, r: Reg) -> bool {
    matches!(lines.width(f, r), Some(Width::W8 | Width::W16))
}

impl Bounds {
    pub fn new() -> Bounds
        ensures { Shapely result }
    {
        Bounds {
            most: [0; ROWS],
            kept: u64::MAX,
            listed: [Reg { id: 0 }; LISTED],
            nlisted: 0,
            handed: [Handed {
                phi: Reg { id: 0 },
                tip: Reg { id: 0 },
                most: 0,
            }; SUMS],
            nhanded: 0,
        }
    }

    fn is_listed(&self, r: Reg) -> bool
        requires { Shapely self.now }
        ensures { result ≡ true → ListedIn self.now r.id }
    {
        for k in 0..self.nlisted {
            if self.listed[k].id == r.id {
                return true;
            }
        }
        false
    }

    fn list(&mut self, f: &Func, t: &Turn, a: Operand)
        requires {
            Shapely self.old
            × InTable f.now t.now
            × Listed self.old f.now t.now
            × Readable f.now t.now a
        }
        ensures { Shapely self.new × Listed self.new f.now t.now }
    {
        if let Operand::Reg { reg } = a {
            if let None = t.writer(f, reg) {
                if self.nlisted < LISTED && !self.is_listed(reg) {
                    self.listed[self.nlisted] = reg;
                    self.nlisted += 1;
                }
            }
        }
    }

    /// Lists the registers from outside that a lane's arithmetic or test reads.
    pub fn list_kept(&mut self, f: &Func, t: &Turn, r: &Roles)
        requires { Shapely self.old × InTable f.now t.now × Shaped f.now × Rolled r.now }
        ensures { Shapely self.new × Listed self.new f.now t.now }
    {
        self.nlisted = 0;
        for row in 0..t.len() {
            if let Role::Lane = r.of[row] {
                match t.row(f, row) {
                    Inst::Bin { lhs, rhs, .. }
                    | Inst::Set {
                        test: Test::Int { lhs, rhs, .. },
                        ..
                    }
                    | Inst::Select {
                        test: Test::Int { lhs, rhs, .. },
                        ..
                    } => {
                        self.list(f, t, lhs);
                        self.list(f, t, rhs);
                    }
                    _ => {}
                }
            }
        }
    }

    /// Whether the turn shifts a product down by 16 bits or more, and the line that writes each
    /// listed register gives 16 bits at most.
    pub fn seem_halves(&self, f: &Func, lines: &Lines, t: &Turn) -> bool
        requires { Shapely self.now × InTable f.now t.now }
    {
        if self.nlisted == 0 || !shifts_product(f, t) {
            return false;
        }
        for k in 0..self.nlisted {
            if !is_half(f, lines, self.listed[k % LISTED]) {
                return false;
            }
        }
        true
    }

    /// Lists the registers of the sums by `Latest`.
    pub fn list_handed(&mut self, f: &Func, t: &Turn, r: &Roles)
        requires { Found f.now t.now × Shapely self.old × Wf r.now }
        ensures { Shapely self.new × SameListed self.old self.new × Hands self.new f.now t.now }
    {
        self.nhanded = 0;
        for nth in 0..r.nsums {
            let sum = r.sums[nth];
            if let Fold::Latest = sum.fold {
                if takes_tip(f, t, sum) {
                    let most = word::mask(own_width(f, t, r, sum.tip));
                    self.handed[self.nhanded] = Handed {
                        phi: sum.phi,
                        tip: sum.tip,
                        most,
                    };
                    self.nhanded += 1;
                }
            }
        }
        for k in 0..self.nhanded {
            if !self.is_settled(f, t, self.handed[k]) {
                self.nhanded = 0;
                return;
            }
        }
    }

    /// Whether the row of the tip keeps to the bound, by what it is or by the bound of what it
    /// takes.
    fn is_settled(&self, f: &Func, t: &Turn, h: Handed) -> bool
        requires { Shapely self.now × Found f.now t.now }
        ensures { T result → Settled self.now f.now t.now h }
    {
        let Some(row) = t.writer(f, h.tip) else {
            return false;
        };
        if let Some(phi) = t.carried(f, row) {
            return self.handed_most(phi) <= h.most;
        }
        own_most(f, t, row) <= h.most
    }

    /// The most that the turn before left in `phi`.
    fn handed_most(&self, phi: Reg) -> u64
        requires { Shapely self.now }
        ensures { HandedMost self.now phi result }
    {
        for k in 0..self.nhanded {
            if self.handed[k].phi.id == phi.id {
                return self.handed[k].most;
            }
        }
        u64::MAX
    }

    pub fn of(&self, f: &Func, t: &Turn, a: Operand) -> u64
        requires { Shapely self.now × InTable f.now t.now × Known self.now f.now t.now a }
        ensures { Most (loop_of f.now t.now) (Small self.now) a result }
    {
        match a {
            Operand::Imm { bits } => bits,
            Operand::Reg { reg } => match t.writer(f, reg) {
                Some(row) => self.most[row],
                None if self.is_listed(reg) => self.kept,
                None => u64::MAX,
            },
        }
    }

    /// The two numbers whose distance the select gives.
    pub fn distance(&self, f: &Func, t: &Turn, test: Test, yes: Operand, no: Operand) -> Option<Two>
        requires {
            Shapely self.now
            × InTable f.now t.now
            × All (Known self.now f.now t.now) (of_test test [])
        }
        ensures { Distant f.now t.now self.now test yes no result }
    {
        let Test::Int { w, .. } = test else {
            return None;
        };
        let Some(two) = distance::between(f, t, test, yes, no) else {
            return None;
        };
        let most = self.of(f, t, two.x) | self.of(f, t, two.y);
        if most <= 0xffff_ffff && most <= word::mask(w) {
            Some(two)
        } else {
            None
        }
    }

    /// What `of` gives, for an operand that a row before this one writes, if any does.
    pub fn of_before(&self, f: &Func, t: &Turn, row: usize, a: Operand) -> u64
        requires { Shapely self.now × InTable f.now t.now × FilledTo self.now f.now t.now row }
        ensures { Most (loop_of f.now t.now) (Small self.now) a result }
    {
        let Operand::Reg { reg } = a else {
            return self.of(f, t, a);
        };
        match t.writer(f, reg) {
            Some(u) => { if u < row { self.most[u] } else { u64::MAX } }
            None => self.of(f, t, a),
        }
    }

    /// A sum or a difference that is clamped fits the width of its terms. So does a magnitude whose
    /// negation is at most 2^w: the negation's low bits are not 0, so it is not 2^w.
    fn of_held(&self, f: &Func, t: &Turn, row: usize, test: Test, yes: Operand, no: Operand) -> u64
        requires {
            Shapely self.now
            × InTable f.now t.now
            × FilledTo self.now f.now t.now row
            × Known self.now f.now t.now yes
            × Known self.now f.now t.now no
        }
        ensures { PicksAtMost f.now t.now self.now test yes no result }
    {
        match clamps::any(f, t, test, yes, no) {
            Some(Held::AddClamped { x, y, w }) => {
                capped(
                    self.of_before(f, t, row, x) | self.of_before(f, t, row, y),
                    w,
                )
            }
            Some(Held::SubClamped { x, y, w }) => {
                capped(
                    self.of_before(f, t, row, x) | self.of_before(f, t, row, y),
                    w,
                )
            }
            Some(Held::Magnitude { w, .. }) => {
                capped(self.of(f, t, yes).saturating_sub(1) | self.of(f, t, no), w)
            }
            _ => u64::MAX,
        }
    }

    fn of_select(
        &self,
        f: &Func,
        t: &Turn,
        row: usize,
        test: Test,
        yes: Operand,
        no: Operand,
    ) -> u64
        requires {
            Shapely self.now
            × InTable f.now t.now
            × FilledTo self.now f.now t.now row
            × All (Known self.now f.now t.now) (of_test test [])
            × Known self.now f.now t.now yes
            × Known self.now f.now t.now no
        }
        ensures { PicksAtMost f.now t.now self.now test yes no result }
    {
        match self.distance(f, t, test, yes, no) {
            Some(two) => self.of(f, t, two.x) | self.of(f, t, two.y),
            None => word::ones_to(self.of(f, t, yes) | self.of(f, t, no)).min(self.of_held(
                f, t, row, test, yes, no,
            )),
        }
    }

    /// A division gives a number of its size. By a number, an unsigned one may give less.
    fn of_div(&self, f: &Func, t: &Turn, op: DivOp, s: Size, lhs: Operand, rhs: Operand) -> u64
        requires { Shapely self.now × InTable f.now t.now × Known self.now f.now t.now lhs }
        ensures { DivMost self.now f.now t.now op s lhs rhs result }
    {
        if let Operand::Imm { bits } = rhs {
            if 0 < bits && bits <= 0xffff_ffff {
                if op == DivOp::Div {
                    return self.of(f, t, lhs) / bits;
                }
                if op == DivOp::Rem {
                    return bits - 1;
                }
            }
        }
        word::mask(word::width_of(s))
    }

    fn of_row(&self, f: &Func, t: &Turn, row: usize) -> u64
        requires {
            Shapely self.now
            × InTable f.now t.now
            × (row < len_of f.now t.now)
            × Orderly [] (rows_of f.now t.now)
            × FilledTo self.now f.now t.now row
            × Hands self.now f.now t.now
        }
        ensures { RowMost self.now f.now t.now row result }
    {
        let plain = self.of_line(f, t, row);
        match mixes::most(self, f, t, row) {
            Some(mixed) if mixed < plain => mixed,
            _ => plain,
        }
    }

    fn of_line(&self, f: &Func, t: &Turn, row: usize) -> u64
        requires {
            Shapely self.now
            × InTable f.now t.now
            × (row < len_of f.now t.now)
            × Orderly [] (rows_of f.now t.now)
            × FilledTo self.now f.now t.now row
            × Hands self.now f.now t.now
        }
        ensures { RowMost self.now f.now t.now row result }
    {
        match t.row(f, row) {
            Inst::Move { src, .. } => match t.carried(f, row) {
                Some(phi) => self.handed_most(phi),
                None => self.of(f, t, src),
            },
            Inst::Bin {
                op,
                s,
                lhs,
                rhs,
                ..
            } => of_bin(op, s, self.of(f, t, lhs), self.of(f, t, rhs), rhs),
            Inst::Div {
                op,
                s,
                lhs,
                rhs,
                ..
            } => self.of_div(f, t, op, s, lhs, rhs),
            Inst::Un { op, s, .. } => of_un(op, s),
            Inst::Sext { to, .. } => word::mask(word::width_of(to)),
            Inst::FloatToInt { s, .. } => word::mask(word::width_of(s)),
            Inst::Zext { from: w, src, .. } | Inst::AssumeFits { w, src, .. } => {
                self.of(f, t, reg(src)).min(word::mask(w))
            }
            Inst::Load { w, .. } => word::mask(w),
            Inst::FloatBin { f: format, .. } => of_float(format),
            Inst::FloatNeg { f: format, .. } => of_float(format),
            Inst::IntToFloat { f: format, .. } => of_float(format),
            Inst::FloatToFloat { to, .. } => of_float(to),
            Inst::Three { op, .. } => match op {
                ThreeOp::Fma { f: format } => of_float(format),
                _ => u64::MAX,
            },
            Inst::Set { .. } => 1,
            Inst::Select { test, yes, no, .. } => self.of_select(f, t, row, test, yes, no),
            _ => u64::MAX,
        }
    }

    pub fn fill(&mut self, f: &Func, t: &Turn, kept: u64)
        requires {
            Shapely self.old
            × InTable f.now t.now
            × Orderly [] (rows_of f.now t.now)
            × Hands self.old f.now t.now
        }
        ensures {
            Shapely self.new
            × Filled self.new f.now t.now
            × (self.new.kept ≡ kept)
            × (self.new.listed ≡ self.old.listed)
            × (self.new.nlisted ≡ self.old.nlisted)
            × (self.new.handed ≡ self.old.handed)
            × (self.new.nhanded ≡ self.old.nhanded)
        }
    {
        self.kept = kept;
        let row_end = t.len();
        for row in 0..row_end {
            self.most[row] = self.of_row(f, t, row);
            if let Some(dst) = written(t.row(f, row)) {
                self.most[row] = self.most[row].min(assumed(f, t, dst));
            }
        }
        let _kept = row_end; // The loop's invariant reads this.
    }
}
