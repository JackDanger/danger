// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What each row of a turn is to the wide loop. The lines that give each stepping value its start
//! are written on the way.

mod checks;
pub mod handed;
pub mod kept;
mod paced;
mod steps;

ghost { from Rattle.expand_theory.specs.Running use Into };
ghost { from Rattle.lower_build.specs.Emits use Whole };
ghost { from Rattle.machine.specs.Sizes use factor };
ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid.types use BinOp, Inst, Operand, Reg-Type as Reg };
ghost {
  from Rattle.vector.specs.Turns.Roles use
    Aiming, ArithStride, BaseYields, BasedUnder, Calm, CarriedRow, Closes, Filled, IndexYields,
    IndexedUnder, IsLatest, KeptTo, Marked, NarrowOk, NarrowRow, NoStep, RoleOf, RolesOk, SizeIs,
    StartUnder, StrideOf, SumUnder, SumsFew, UnderAll, Wf, Widened, Yields, held_at
};
ghost { from Rattle.vector.specs.Sizes use RolesSized };
ghost { from Rattle.vector.specs.View use Found, InTable, len_of, row_at };
ghost { from Rattle.vector.types use roles-Role as Role };
ghost { from Rattle.vector_theory.specs.Guards use Gives };

use crate::turn::{ROWS, Turn, written};
use expand::emit::into_new;
use handed::handed_on;
use ids::Class;
use machine::{Scale, Size, Width};
use mid::{Addr, Base, BinOp, Cond, Func, Index, Inst, Operand, Reg, Test};
use mid_func::build;
use mid_func::operand::{imm, reg, same};
use steps::guess_step;
use support::word;

/// The sums that a turn may have. A further register that is carried gets no role.
pub const SUMS: usize = 8;

#[derive(Clone, Copy)]
pub enum Role {
    /// `start` in the first turn, and `by` more in each turn after it.
    Step { start: Operand, by: u64 },
    /// A value of its own in each turn, held in lanes.
    Lane,
    /// A value of the sum: `of` is the register that the row's value first stood in.
    Sum { nth: usize, of: Reg },
    /// A row with no rule, which does no harm unless it is needed.
    Other,
    /// What `phi` held before the loop, and `per` for each turn, once more if `ahead`. `start` holds
    /// its first value.
    Paced {
        phi: Reg,
        start: Reg,
        per: Reg,
        ahead: bool,
    },
}

/// How a sum takes in each part.
#[derive(Clone, Copy)]
pub enum Fold {
    /// No row has added to the sum yet.
    Unseen,
    By { op: BinOp, s: Size },
    /// The lesser or the greater of two values by `order`. `first` says that the left side of the
    /// test is the value taken where it holds.
    Picks { order: Cond, first: bool },
    /// Each part takes the place of the one before, which the next turn reads as a lane.
    Latest,
}

/// `phi` carries the sum from turn to turn. `tip` is its latest value in the turn, and `prior` the
/// one before.
#[derive(Clone, Copy)]
pub struct Sum {
    pub phi: Reg,
    pub fold: Fold,
    pub tip: Reg,
    pub prior: Reg,
}

#[derive(Drop)]
pub struct Roles {
    pub of: [Role; ROWS],
    /// The row adds to a sum only where a later row picks it.
    pub is_guarded: [bool; ROWS],
    pub sums: [Sum; SUMS],
    pub nsums: usize,
    /// What the counter held before a first turn that steps it in 32 bits.
    pub narrow_start: Option<Reg>,
    /// Where a row that loads from a place that stays has what it reads, loaded before the tests.
    pub held: [Option<Reg>; ROWS],
    pub ok: bool,
}

const NO_REG: Reg = Reg { id: 0 };

/// The part of an address that is a base, as it stands in the first turn, and its step.
#[derive(Clone, Copy)]
struct Based {
    base: Base,
    by: u64,
}

/// The part that is an index likewise.
#[derive(Clone, Copy)]
struct Indexed {
    index: Index,
    by: u64,
}

impl Roles {
    pub fn new() -> Roles
        ensures { Wf result }
    {
        Roles {
            of: [Role::Other; ROWS],
            is_guarded: [false; ROWS],
            sums: [Sum {
                phi: NO_REG,
                fold: Fold::Unseen,
                tip: NO_REG,
                prior: NO_REG,
            }; SUMS],
            nsums: 0,
            narrow_start: None,
            held: [None; ROWS],
            ok: true,
        }
    }

    pub fn role(&self, f: &Func, t: &Turn, a: Operand) -> Role
        requires { InTable f.now t.now }
        ensures { RoleOf f.now t.now self.now a result }
    {
        if let Operand::Reg { reg } = a {
            if let Some(row) = t.writer(f, reg) {
                return self.of[row];
            }
        }
        Role::Step { start: a, by: 0 }
    }

    fn is_value(&self, f: &Func, t: &Turn, a: Operand) -> bool
        requires { InTable f.now t.now }
    {
        match self.role(f, t, a) {
            Role::Step { .. } | Role::Lane | Role::Paced { .. } => true,
            Role::Sum { .. } | Role::Other => false,
        }
    }

    fn lane_of(&self, f: &Func, t: &Turn, a: Operand, b: Operand) -> Role
        requires { InTable f.now t.now }
        ensures { NoStep result }
    {
        if self.is_value(f, t, a) && self.is_value(f, t, b) {
            Role::Lane
        } else {
            Role::Other
        }
    }

    fn tested(&self, f: &Func, t: &Turn, test: Test) -> Role
        requires { InTable f.now t.now }
        ensures { NoStep result }
    {
        match test {
            Test::Int { lhs, rhs, .. } => self.lane_of(f, t, lhs, rhs),
            Test::Float { lhs, rhs, .. } => self.lane_of(f, t, reg(lhs), reg(rhs)),
        }
    }

    /// The base of an address, where its register's start is held, and its step.
    fn base_of(&self, f: &Func, t: &Turn, out: &mut Func, base: Base) -> Option<Based>
        requires { InTable f.now t.now × Sized out.old }
        ensures {
            Sized out.new
            × Gives out.old out.new (BaseYields f.now t.now self.now out.old.nregs base result)
            × (Whole out.new → BasedUnder out.new.nregs result)
        }
    {
        match base {
            Base::Reg { reg: r } => {
                let Role::Step { start, by } = self.role(f, t, reg(r)) else {
                    return None;
                };
                let base = Base::Reg {
                    reg: into_new(out, start),
                };
                Some(Based { base, by })
            }
            Base::Area => Some(Based {
                base: Base::Area,
                by: 0,
            }),
        }
    }

    /// The index of an address likewise.
    fn index_of(&self, f: &Func, t: &Turn, out: &mut Func, index: Index) -> Option<Indexed>
        requires { InTable f.now t.now × Sized out.old }
        ensures {
            Sized out.new
            × Gives out.old out.new (IndexYields f.now t.now self.now out.old.nregs index result)
            × (Whole out.new → IndexedUnder out.new.nregs result)
        }
    {
        match index {
            Index::Scaled { reg: r, scale } => {
                let Role::Step { start, by } = self.role(f, t, reg(r)) else {
                    return None;
                };
                let index = Index::Scaled {
                    reg: into_new(out, start),
                    scale,
                };
                Some(Indexed {
                    index,
                    by: word::mul(by, scaled(scale)),
                })
            }
            Index::None => Some(Indexed {
                index: Index::None,
                by: 0,
            }),
        }
    }

    /// The address in the first turn, less its displacement, and its step.
    pub fn address(&self, f: &Func, t: &Turn, out: &mut Func, addr: Addr) -> Role
        requires { InTable f.now t.now × Sized out.old }
        ensures {
            Sized out.new
            × Gives out.old out.new (Aiming f.now t.now self.now out.old.nregs addr result)
            × (Whole out.new → StartUnder out.new.nregs result)
        }
    {
        let Some(b) = self.base_of(f, t, out, addr.base) else {
            return Role::Other;
        };
        let Some(i) = self.index_of(f, t, out, addr.index) else {
            return Role::Other;
        };
        let first = Addr {
            base: b.base,
            index: i.index,
            disp: 0,
        };
        let dst = build::fresh(out, Class::Int);
        build::push(out, Inst::Lea { dst, addr: first });
        Role::Step {
            start: reg(dst),
            by: word::add(b.by, i.by),
        }
    }

    /// Marks a counter that steps by 1 in 32 bits.
    fn note_narrow(&mut self, f: &Func, t: &Turn, held: Reg, phi: Reg, by: u64)
        requires { InTable f.now t.now × Wf self.old }
        ensures { Widened f.now t.now held phi by self.old self.new }
    {
        if self.narrow_start.is_some() {
            return;
        }
        if by != 1 {
            return;
        }
        if !is_narrow(f, t, held) {
            return;
        }
        self.narrow_start = Some(phi);
    }

    /// The row that takes `phi` into `held` starts a value that steps, or else a sum.
    fn carried(&mut self, f: &Func, t: &Turn, out: &mut Func, held: Reg, phi: Reg) -> Role
        requires { Found f.now t.now × Sized out.old × Wf self.old }
        ensures {
            Sized out.new
            × Gives out.old out.new (λ area ρ ρ'. (n : ℕ)
                → CarriedRow f.now t.now held phi n
                → Yields f.now t.now self.old self.new out.old.nregs n result area ρ ρ')
            × ((n : ℕ)
                → CarriedRow f.now t.now held phi n
                → Marked f.now t.now self.old self.new n result)
            × (Whole out.new → StartUnder out.new.nregs result)
        }
    {
        if let Some(by) = guess_step(f, t, phi) {
            if by == 0 {
                return Role::Other;
            }
            self.note_narrow(f, t, held, phi, by);
            let start = reg(into_new(out, reg(phi)));
            return Role::Step { start, by };
        }
        if self.nsums == SUMS {
            return Role::Other;
        }
        let nth = self.nsums;
        if let Some(tip) = handed_on(f, t, held, phi) {
            self.sums[nth] = Sum {
                phi,
                fold: Fold::Latest,
                tip,
                prior: held,
            };
            self.nsums += 1;
            return Role::Lane;
        }
        self.sums[nth] = Sum {
            phi,
            fold: Fold::Unseen,
            tip: held,
            prior: held,
        };
        self.nsums += 1;
        Role::Sum { nth, of: held }
    }

    /// A counter that steps in 32 bits does not wrap in the turns that are taken.
    fn size_of(&self, t: &Turn, dst: Reg, s: Size) -> Size
        ensures { SizeIs self.now t.now dst s result }
    {
        match self.narrow_start {
            Some(_) if dst.id == t.count.id => Size::S64,
            _ => s,
        }
    }

    /// Takes `dst` as the sum's next value, if it is made from the latest.
    fn advance(&mut self, nth: usize, of: Reg, dst: Reg, fold: Fold) -> Role
        requires { Wf self.old × (nth < 8) }
        ensures { NoStep result × Calm self.old self.new }
    {
        let sum = self.sums[nth];
        if of.id != sum.tip.id {
            self.ok = false;
            return Role::Other;
        }
        if !may_follow(sum.fold, fold) {
            self.ok = false;
            return Role::Other;
        }
        self.sums[nth] = Sum {
            phi: sum.phi,
            fold,
            tip: dst,
            prior: sum.tip,
        };
        Role::Sum { nth, of: dst }
    }

    fn bin(&mut self, f: &Func, t: &Turn, out: &mut Func, inst: Inst) -> Role
        requires { InTable f.now t.now × Sized out.old × Wf self.old }
        ensures {
            Sized out.new
            × Gives out.old out.new (λ area ρ ρ'. (n : ℕ)
                → n < len_of f.now t.now
                → row_at f.now t.now n ≡ inst
                → Yields f.now t.now self.old self.new out.old.nregs n result area ρ ρ')
            × Calm self.old self.new
            × (Whole out.new → StartUnder out.new.nregs result)
        }
    {
        let Inst::Bin {
            op,
            s,
            dst,
            lhs,
            rhs,
        } = inst
        else {
            return Role::Other;
        };
        let fold = Fold::By { op, s };
        match self.role(f, t, lhs) {
            Role::Step { start: a, by } => match self.role(f, t, rhs) {
                Role::Step {
                    start: b,
                    by: other,
                } => {
                    let size = self.size_of(t, dst, s);
                    match stride(op, size, by, other, b) {
                        Some(by) => started(out, op, size, a, b, by),
                        None => Role::Lane,
                    }
                }
                Role::Sum { nth, of } if folds(op) => self.advance(nth, of, dst, fold),
                other => other_or_lane(other),
            },
            Role::Sum { nth, of } if folds(op) && self.is_value(f, t, rhs) => {
                self.advance(nth, of, dst, fold)
            }
            Role::Lane => match self.role(f, t, rhs) {
                Role::Sum { nth, of } if folds(op) => self.advance(nth, of, dst, fold),
                other => other_or_lane(other),
            },
            _ => Role::Other,
        }
    }

    /// A choice between a sum and a part, or between two values of a sum.
    fn select(
        &mut self,
        f: &Func,
        t: &Turn,
        test: Test,
        dst: Reg,
        yes: Operand,
        no: Operand,
    ) -> Role
        requires { InTable f.now t.now × Wf self.old }
        ensures { NoStep result × Calm self.old self.new }
    {
        let first = self.role(f, t, yes);
        let second = self.role(f, t, no);
        if let Role::Sum { nth, of } = first {
            if let Role::Sum { of: other, .. } = second {
                return self.guarded(f, t, test, dst, nth, of, other);
            }
            return self.picked(test, dst, nth, of, yes);
        }
        if let Role::Sum { nth, of } = second {
            return self.picked(test, dst, nth, of, yes);
        }
        match self.tested(f, t, test) {
            Role::Lane => self.lane_of(f, t, yes, no),
            other => other,
        }
    }

    fn picked(&mut self, test: Test, dst: Reg, nth: usize, of: Reg, a: Operand) -> Role
        requires { Wf self.old × (nth < 8) }
        ensures { NoStep result × Calm self.old self.new }
    {
        if let Test::Int { cond, lhs, .. } = test {
            let first = same(lhs, a);
            let fold = Fold::Picks { order: cond, first };
            if cond != Cond::Eq && cond != Cond::Ne {
                return self.advance(nth, of, dst, fold);
            }
        }
        self.ok = false;
        Role::Other
    }

    fn guarded(
        &mut self,
        f: &Func,
        t: &Turn,
        test: Test,
        dst: Reg,
        nth: usize,
        a: Reg,
        b: Reg,
    ) -> Role
        requires { InTable f.now t.now × Wf self.old × (nth < 8) }
        ensures { NoStep result × Calm self.old self.new }
    {
        let sum = self.sums[nth];
        let are_last = (a.id == sum.tip.id && b.id == sum.prior.id)
            || (b.id == sum.tip.id && a.id == sum.prior.id);
        if let Role::Lane = self.tested(f, t, test) {
            if let Some(row) = t.writer(f, sum.tip) {
                if are_last && a.id != b.id {
                    self.is_guarded[row] = true;
                    return self.advance(nth, sum.tip, dst, sum.fold);
                }
            }
        }
        self.ok = false;
        Role::Other
    }

    /// Whether some sum is a product, which waits long for the turn before.
    pub fn has_product(&self) -> bool
        requires { RolesSized self.now }
    {
        for nth in 0..SUMS {
            let sum = self.sums[nth];
            if nth < self.nsums && matches!(sum.fold, Fold::By { op: BinOp::Mul, .. }) {
                return true;
            }
        }
        false
    }

    /// The sum by `Latest` that `phi` carries.
    pub fn latest(&self, phi: Reg) -> Option<usize>
        requires { Wf self.now }
        ensures { IsLatest self.now phi result }
    {
        for nth in 0..self.nsums {
            if let Fold::Latest = self.sums[nth].fold {
                if self.sums[nth].phi.id == phi.id {
                    return Some(nth);
                }
            }
        }
        None
    }

    /// The sum by `Latest` that hands what `r` holds to the next turn.
    pub fn handing(&self, r: Reg) -> Option<usize>
        requires { Wf self.now }
        ensures { (nth : ℕ) → result ≡ Option.some nth → nth < self.now.nsums }
    {
        for nth in 0..self.nsums {
            if let Fold::Latest = self.sums[nth].fold {
                if self.sums[nth].tip.id == r.id {
                    return Some(nth);
                }
            }
        }
        None
    }

    /// A move passes its value on, and one to the phi of a sum by `Latest` ends that sum's turn.
    fn moved(&self, f: &Func, t: &Turn, dst: Reg, src: Operand) -> Role
        requires { Wf self.now × Found f.now t.now }
        ensures { RoleOf f.now t.now self.now src result ⊎ SumUnder self.now result }
    {
        match self.latest(dst) {
            Some(nth) => Role::Sum {
                nth,
                of: self.sums[nth].tip,
            },
            None => self.role(f, t, src),
        }
    }

    /// The role of a row that loads or stores.
    fn accessed(&self, row: usize) -> Role
        requires { Wf self.now × (row < 512) }
        ensures {
            (result ≡ Role.Lane)
            ⊎ ((h : Reg) × (held_at self.now row ≡ Option.some h)
                × (result ≡ (let start = Operand.Reg h in let by : ℕ = 0 in Role.Step start by)))
        }
    {
        match self.held[row] {
            Some(held) => Role::Step {
                start: reg(held),
                by: 0,
            },
            None => Role::Lane,
        }
    }

    fn row(&mut self, f: &Func, t: &Turn, out: &mut Func, row: usize) -> Role
        requires {
            Found f.now t.now
            × Sized out.old
            × Wf self.old
            × (row < len_of f.now t.now)
            × (Whole out.old → UnderAll f.now self.old row out.old.nregs)
            × (Whole out.old → KeptTo f.now t.now self.old out.old.nregs)
        }
        ensures {
            Sized out.new
            × Gives out.old out.new (Yields f.now t.now self.old self.new out.old.nregs row result)
            × Marked f.now t.now self.old self.new row result
            × (Whole out.new → StartUnder out.new.nregs result)
        }
    {
        let inst = t.row(f, row);
        match inst {
            Inst::Move { dst, src } => match t.carried(f, row) {
                Some(phi) => self.carried(f, t, out, dst, phi),
                None => self.moved(f, t, dst, src),
            },
            Inst::AssumeFits { src, .. } => self.role(f, t, reg(src)),
            Inst::Bin { .. } => self.bin(f, t, out, inst),
            Inst::Lea { addr, .. } => match self.address(f, t, out, addr) {
                Role::Step { start, by } => {
                    let disp = imm(word::unsigned(addr.disp as i64));
                    started(out, BinOp::Add, Size::S64, start, disp, by)
                }
                _ => Role::Other,
            },
            Inst::Load { .. } | Inst::Store { .. } => self.accessed(row),
            Inst::Set { test, .. } => self.tested(f, t, test),
            Inst::Select { test, dst, yes, no } => self.select(f, t, test, dst, yes, no),
            Inst::Div { lhs, rhs, .. } | Inst::Lanes { lhs, rhs, .. } => {
                self.lane_of(f, t, lhs, rhs)
            }
            Inst::FloatBin { lhs, rhs, .. } => self.lane_of(f, t, reg(lhs), reg(rhs)),
            Inst::Three { a, b, c, .. } if self.is_value(f, t, reg(c)) => {
                self.lane_of(f, t, reg(a), reg(b))
            }
            Inst::Un { src, .. }
            | Inst::Zext { src, .. }
            | Inst::Sext { src, .. }
            | Inst::FloatNeg { src, .. }
            | Inst::FloatToFloat { src, .. }
            | Inst::FloatToInt { src, .. }
            | Inst::IntToFloat { src, .. } => self.lane_of(f, t, reg(src), reg(src)),
            _ => Role::Other,
        }
    }

    /// Reads the rows. With `holds`, a fault in a row or a sum leaves `ok` true, since a copy of
    /// the loop uses neither: `ok` then speaks only of the steps, the fit of the sums and the
    /// starts.
    pub fn fill(&mut self, f: &Func, t: &Turn, out: &mut Func, holds: bool)
        requires {
            Found f.now t.now
            × Sized out.old
            × Wf self.old
            × (Whole out.old → f.now.nregs ≤ out.old.nregs)
            × (Whole out.old → KeptTo f.now t.now self.old out.old.nregs)
        }
        ensures {
            Sized out.new
            × Wf self.new
            × SumsFew f.now t.now self.new
            × NarrowOk f.now t.now self.new
            × Gives out.old out.new (Filled f.now t.now self.new)
            × (Whole out.new → RolesOk f.now t.now self.new out.new.nregs)
            × (self.new.ok ≡ true → Closes f.now t.now self.new)
            × (self.new.held ≡ self.old.held)
        }
    {
        self.nsums = 0;
        self.narrow_start = None;
        self.ok = true;
        let row_end = t.len();
        for row in 0..row_end {
            self.is_guarded[row] = false;
            let role = self.role_of(f, t, out, row);
            self.of[row] = self.checked(role);
        }
        let _kept = row_end; // The loop's invariant reads this.
        let sums = self.sums_close(f, t);
        let steps = self.steps_close(f, t);
        let fit = self.sums_fit(f);
        let stand = self.starts_stand(f, t);
        self.ok |= holds;
        self.ok &= sums | holds;
        self.ok &= steps;
        self.ok &= fit;
        self.ok &= stand;
    }

    /// Whether the register can be given what the last turn leaves in it, with no turn run.
    pub fn is_restored(&self, f: &Func, t: &Turn, row: usize) -> bool
        requires {
            InTable f.now t.now
            × (row < len_of f.now t.now)
            × Wf self.now
            × SumsFew f.now t.now self.now
        }
    {
        match self.of[row] {
            Role::Step { .. } | Role::Paced { .. } => true,
            Role::Sum { nth, of } => of.id == self.sums[nth].tip.id,
            Role::Lane => match written(t.row(f, row)) {
                Some(dst) => self.handing(dst).is_some(),
                None => true,
            },
            Role::Other => written(t.row(f, row)).is_none(),
        }
    }
}

pub fn scaled(scale: Scale) -> u64
    ensures { result ≡ factor scale }
{
    match scale {
        Scale::X1 => 1,
        Scale::X2 => 2,
        Scale::X4 => 4,
        Scale::X8 => 8,
    }
}

/// Whether the counter is `held` and 1 more, in 32 bits, and is tested in 32 bits.
fn is_narrow(f: &Func, t: &Turn, held: Reg) -> bool
    requires { InTable f.now t.now }
    ensures { result ≡ true → NarrowRow f.now t.now held }
{
    if let Some(row) = t.writer(f, t.count) {
        if let Inst::Bin {
            op: BinOp::Add,
            s: Size::S32,
            lhs,
            rhs: Operand::Imm { bits: 1 },
            ..
        } = t.row(f, row)
        {
            return same(lhs, reg(held)) && t.w == Width::W32;
        }
    }
    false
}

fn other_or_lane(role: Role) -> Role
    ensures { NoStep result }
{
    match role {
        Role::Step { .. } | Role::Lane | Role::Paced { .. } => Role::Lane,
        Role::Sum { .. } | Role::Other => Role::Other,
    }
}

fn folds(op: BinOp) -> bool {
    matches!(
        op,
        BinOp::Add | BinOp::Mul | BinOp::And | BinOp::Or | BinOp::Xor
    )
}

fn may_follow(before: Fold, next: Fold) -> bool {
    match before {
        Fold::Unseen => true,
        Fold::By { op, s } => match next {
            Fold::By { op: other, s: size } => op == other && s == size,
            _ => false,
        },
        Fold::Picks { .. } | Fold::Latest => false,
    }
}

/// The step of the operation's result, from the steps of its operands.
fn stride(op: BinOp, s: Size, a: u64, b: u64, rhs: Operand) -> Option<u64>
    ensures { (by : ℕ) → result ≡ Option.some by → StrideOf op s a b rhs by }
{
    if a == 0 && b == 0 {
        return Some(0);
    }
    if s != Size::S64 {
        return None;
    }
    match op {
        BinOp::Add => Some(word::add(a, b)),
        BinOp::Sub => Some(word::sub(a, b)),
        BinOp::Mul => times(a, b, rhs),
        BinOp::Shl => shifted(a, b, rhs),
        _ => None,
    }
}

fn times(a: u64, b: u64, rhs: Operand) -> Option<u64>
    ensures { (by : ℕ) → result ≡ Option.some by → ArithStride BinOp.Mul a b rhs by }
{
    if b != 0 {
        return None;
    }
    let Operand::Imm { bits } = rhs else {
        return None;
    };
    Some(word::mul(a, bits))
}

fn shifted(a: u64, b: u64, rhs: Operand) -> Option<u64>
    ensures { (by : ℕ) → result ≡ Option.some by → ArithStride BinOp.Shl a b rhs by }
{
    if b != 0 {
        return None;
    }
    let Operand::Imm { bits } = rhs else {
        return None;
    };
    if bits >= 32 {
        return None;
    }
    Some(word::mul(a, 1 << bits))
}

fn started(out: &mut Func, op: BinOp, s: Size, lhs: Operand, rhs: Operand, by: u64) -> Role
    requires { Sized out.old }
    ensures {
        Sized out.new
        × ((d : Reg) × (result ≡ (let start = Operand.Reg d in Role.Step start by))
            × Into out.old out.new (Inst.Bin op s d lhs rhs) d)
    }
{
    let dst = build::fresh(out, Class::Int);
    let inst = Inst::Bin {
        op,
        s,
        dst,
        lhs,
        rhs,
    };
    build::push(out, inst);
    let start = reg(dst);
    Role::Step { start, by }
}
