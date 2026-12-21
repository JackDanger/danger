// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Drops a comparison whose result the flags already hold. Blocks are walked in reverse postorder,
//! and a block with one incoming edge starts with the state that its predecessor left.

ghost { from Rattle.ids.specs.Rows use rows };
ghost { from Rattle.low_func.specs.Named use CallFits };
ghost { from Rattle.machine.types use Reg };
ghost { from Rattle.mid_flow.specs.Flow use Begins, Linked, PredIn, len_at };
ghost { from Rattle.mid_flow.specs.Walk use id_at };
ghost { from Rattle.select_base.specs.Steps use Orders };
ghost { from Rattle.wide_low.specs.Grown use Sized };
ghost { from Rattle.wide_low.specs.TheConstants use BLOCKS, INSTS };
ghost { from Rattle.wide_low.types use Inst, Inst as Inst__ };
ghost { from Rattle.x64.specs.Places use imm_val };
ghost { from Rattle.x64.types use AluOp, Cond, Op-Type as Op, Rm };
ghost {
  from Rattle.x64_select.specs.Flags use
    AsksAgain, BlockIn, BlockSwept, Carries, Clear, FlagsSized, FlagsStay, FollowsIf, KnownFrom,
    Leads, RowsFit, SetBy, StateShape, SweptOr, Unsaid, Weaker, compared_state, end_at, gprs_of,
    known_of, reads_of, rows_from, sole_of, source_of
};
ghost { from Rattle.x64_select.specs.Steps use locs_of, logic_op };
ghost { from Rattle.x64_select.types use flags-FlagState as FlagState, flags-Side as Side };
ghost { from Rattle.x64_select_theory.specs.Swept use Answered, Follows, Goes, reads };
ghost { from RattleLemmas.Tests use Passes as T, is_one_of as has_key };
ghost { from native.List use get_elem? as get_elem__, get_or };
ghost { from std.List use map };
ghost { from std.Option use some };

use crate::reads::{Reads, flags_read, writes_flags};
use ids::{ENTRY, Label, Run, Signatures};
use low_func::regs::Locs;
use low_func::target::Machine;
use low_func::{regs, shape};
use machine::{Reg, Width};
use mid_flow::graph::Graph;
use support::{run, word};
use wide_low::{BLOCKS, CASES, Loc};
use wide_x64_low::{Func, Inst, Term};
use x64::{AluOp, BitOp, BitsOp, Cond, Imm, Op, Rm, ShiftOp, UnaryOp};
use x64_machine::X64;
use x64_support::imm_width;

#[derive(Clone, Copy)]
pub enum Side {
    Reg { reg: Reg },
    Constant { bits: u64 },
}

/// The block that goes to a label: one alone, or not known to be one.
#[derive(Drop)]
enum Source {
    Sole { block: u32 },
    Many,
}

/// What the flags say about the registers' current values.
#[derive(Clone, Copy)]
pub enum FlagState {
    Nothing,
    /// They are those of `cmp a, b`.
    Compared { w: Width, a: Reg, b: Side },
    /// ZF and SF are those of `test reg, reg`, as after an add. After a test or a logic operation
    /// CF and OF are too, which is `wholly`. `written` says that an instruction of width `w` wrote
    /// `reg`, so at 32 bits its upper half is zero.
    Tested {
        w: Width,
        reg: Reg,
        wholly: bool,
        written: bool,
    },
    /// CF is the low bit of `reg`, as after `setb`.
    Held { reg: Reg },
    /// The same, and `zero` holds 0, so that `bt reg, zero` changes nothing that this says.
    Raised { reg: Reg, zero: Reg },
    /// Nothing of the flags, but `to` holds what `from` does.
    Copied { to: Reg, from: Reg },
    /// `reg` took `a - b`, so they are those of `cmp a, b`, and ZF and SF speak of `reg`.
    Subtracted { w: Width, reg: Reg, a: Reg, b: Reg },
    /// `reg` took `a + b`, so CF says that it is below each, and ZF and SF speak of it.
    Added { w: Width, reg: Reg, a: Reg, b: Reg },
}

#[derive(Drop)]
pub struct Scratch {
    pub left: [FlagState; BLOCKS],
    pub list: Locs,
}

/// What is known of the flags at a block comes from the one block that goes there, so a block's
/// comparison may be dropped only if the blocks are as the graph says. Where they are not, or where
/// a block reads flags that it did not set, the function stays as it is.
pub fn drop_redundant_compares(f: &mut Func, sigs: &Signatures, g: &Graph, s: &mut Scratch)
    requires { Sized f.old × FlagsSized s.old × Orders g.now f.old.nblocks }
    ensures { Sized f.new × FlagsSized s.new × SweptOr f.old f.new }
{
    if !can_sweep(f, sigs, g) {
        return;
    }
    for b in 0..f.nblocks {
        s.left[b] = FlagState::Nothing;
    }
    for i in 0..g.norder {
        let label = g.order[i];
        let known = known_from(g, s, label, i);
        s.left[label.id as usize] = block(f, sigs, label, known, &mut s.list);
    }
}

/// What the one block that goes to a label left, if it came before the ith.
fn known_from(g: &Graph, s: &Scratch, label: Label, i: usize) -> FlagState
    requires {
        FlagsSized s.now × Linked g.now × (i < g.now.norder) × (label.id ≡ id_at g.now.order i)
    }
    ensures { KnownFrom g.now s.now.left label.id i (known_of result) }
{
    let Source::Sole { block } = sole_source(g, label) else {
        return FlagState::Nothing;
    };
    if label.id == ENTRY.id || g.rank[block as usize] >= i as u32 {
        return FlagState::Nothing;
    }
    s.left[block as usize]
}

/// The block that alone goes to a label, if the graph lists one.
fn sole_source(g: &Graph, label: Label) -> Source
    requires { (label.id < BLOCKS) × (len_at g.now label.id ≡ 1 → PredIn g.now label.id 0) }
    ensures { source_of result ≡ sole_of g.now label.id }
{
    let run = g.preds[label.id as usize];
    if run.len != 1 {
        return Source::Many;
    }
    Source::Sole {
        block: g.sources[run.first as usize].id,
    }
}

fn agrees_with_source(f: &Func, g: &Graph, to: Label, b: u32) -> bool
    requires { Sized f.now × Begins g.now f.now.nblocks }
    ensures { T result → Leads g.now to.id b }
{
    if to.id as usize >= f.nblocks {
        return false;
    }
    match sole_source(g, to) {
        Source::Many => true,
        Source::Sole { block } => block == b,
    }
}

/// Whether the graph's sole sources agree with where a block goes.
fn edges_agree(f: &Func, g: &Graph, b: u32) -> bool
    requires { Sized f.now × (b < BLOCKS) × Begins g.now f.now.nblocks }
    ensures { T result → (x : ℕ) → Goes (end_at f.now b) x → Leads g.now x b }
{
    let term = f.blocks[b as usize].term;
    match term {
        Term::Jmp { to } => agrees_with_source(f, g, to, b),
        Term::Jcc { yes, no, .. } | Term::JccEither { yes, no, .. } => {
            agrees_with_source(f, g, yes, b) && agrees_with_source(f, g, no, b)
        }
        Term::Table { cases, .. } => cases_agree(f, g, cases, b),
        Term::Ret | Term::Trap => true,
    }
}

fn cases_agree(f: &Func, g: &Graph, cases: Run, b: u32) -> bool
    requires { Sized f.now × Begins g.now f.now.nblocks }
    ensures {
        T result
        → (k x : ℕ) → get_elem__ (map (λ c. c.to.id) (rows f.now.cases cases)) k ≡ some x
        → Leads g.now x b
    }
{
    if cases.first as usize + cases.len as usize > CASES {
        return false;
    }
    for k in 0..cases.len {
        if !agrees_with_source(f, g, f.cases[(cases.first + k) as usize].to, b) {
            return false;
        }
    }
    true
}

/// Whether the calls among some rows have signatures that `regs::writes` can read.
fn calls_fit(f: &Func, sigs: &Signatures, run: Run) -> bool
    requires { Sized f.now × (run.first + run.len ≤ INSTS) }
    ensures {
        T result
        → (r : ℕ) → run.first ≤ r
        → r < run.first + run.len
        → CallFits sigs.now (get_or f.now.insts r Inst__.Nop)
    }
{
    for row in run.first..run.first + run.len {
        if !shape::inst_fits(sigs, &f.insts[row as usize]) {
            return false;
        }
    }
    true
}

/// Whether every block's rows lie in order within the table, reads no flags that came before it
/// and goes only where the graph says.
fn can_sweep(f: &Func, sigs: &Signatures, g: &Graph) -> bool
    requires { Sized f.now × Begins g.now f.now.nblocks }
    ensures { T result → Clear f.now g.now sigs.now f.now.nblocks }
{
    let mut end = 0;
    for b in 0..f.nblocks {
        let insts = f.blocks[b].insts;
        if insts.first < end || !run::within(insts, f.ninsts) {
            return false;
        }
        end = insts.first + insts.len;
        let label = Label { id: b as u32 };
        if !flags_read(f, label, insts.first).is_nothing()
            || !edges_agree(f, g, label.id)
            || !calls_fit(f, sigs, insts)
        {
            return false;
        }
    }
    true
}

fn block(
    f: &mut Func,
    sigs: &Signatures,
    label: Label,
    entry: FlagState,
    list: &mut Locs,
) -> FlagState
    requires { Sized f.old × BlockIn f.old label.id × RowsFit f.old sigs.now label.id }
    ensures { Sized f.new × BlockSwept f.old f.new label.id (known_of entry) (known_of result) }
{
    let insts = f.blocks[label.id as usize].insts;
    let mut known = entry;
    for row in insts.first..insts.first + insts.len {
        if is_redundant(f, label, row, known) {
            f.insts[row as usize] = Inst::Nop;
        } else {
            let ahead = next_sums(f, row, insts);
            let inst = &f.insts[row as usize];
            known = match of_pair(inst, known, ahead) {
                Some(found) => found,
                None => after(inst, left_by(sigs, inst, known, list)),
            };
        }
    }
    match f.blocks[label.id as usize].term {
        Term::Table { .. } => FlagState::Nothing,
        Term::Jmp { .. } | Term::Jcc { .. } | Term::JccEither { .. } | Term::Ret | Term::Trap =>
            known,
    }
}

fn is_among(r: Reg, a: Reg, b: Reg, c: Reg) -> bool
    ensures { T (not result) → (a.n ≢ r.n) × (b.n ≢ r.n) × (c.n ≢ r.n) }
{
    a.n == r.n || b.n == r.n || c.n == r.n
}

impl FlagState {
    fn names(self, r: Reg) -> bool
        ensures { T (not result) → Unsaid (known_of self) r }
    {
        match self {
            FlagState::Nothing => false,
            FlagState::Compared { a, b, .. } => match b {
                Side::Reg { reg } => a.n == r.n || reg.n == r.n,
                Side::Constant { .. } => a.n == r.n,
            },
            FlagState::Tested { reg, .. } => reg.n == r.n,
            FlagState::Copied { to, from } => is_among(r, to, from, from),
            FlagState::Subtracted { reg, a, b, .. } => is_among(r, reg, a, b),
            FlagState::Added { reg, a, b, .. } => is_among(r, reg, a, b),
            FlagState::Held { reg } => reg.n == r.n,
            FlagState::Raised { reg, zero } => is_among(r, reg, zero, zero),
        }
    }

    /// The part that speaks of the result alone.
    fn of_result(self) -> FlagState
        ensures { Weaker (known_of self) (known_of result) }
    {
        match self {
            FlagState::Subtracted { w, reg, .. } | FlagState::Added { w, reg, .. } => {
                result(false, w, reg)
            }
            _ => self,
        }
    }

    /// The part that speaks of the operands alone.
    fn of_operands(self) -> FlagState
        ensures { Weaker (known_of self) (known_of result) }
    {
        match self {
            FlagState::Subtracted { w, a, b, .. } => FlagState::Compared {
                w,
                a,
                b: Side::Reg { reg: b },
            },
            _ => self,
        }
    }

    fn is_compared(self, w: Width, a: Reg, b: Side) -> bool
        ensures { T result → known_of self ≡ known_of (FlagState.Compared w a b) }
    {
        match self {
            FlagState::Compared {
                w: width,
                a: first,
                b: second,
            } => w == width && a.n == first.n && b.same_side(second),
            _ => false,
        }
    }

    /// Whether CF is that of `cmp sum, part`.
    fn carries(self, w: Width, sum: Reg, part: Side) -> bool
        ensures { T result → Carries (known_of self) w sum part }
    {
        match self {
            FlagState::Added {
                w: width,
                reg,
                a,
                b,
            } => {
                let is_part = part.same_side(Side::Reg { reg: a })
                    || part.same_side(Side::Reg { reg: b });
                w == width && sum.n == reg.n && is_part
            }
            _ => false,
        }
    }

    fn is_tested(self, w: Width, reg: Reg, reads: Reads) -> bool
        ensures {
            T result → Answered (known_of self) (Op.Test w (Rm.Reg reg) reg) (reads_of reads)
        }
    {
        let FlagState::Tested {
            w: width,
            reg: of,
            wholly,
            written,
        } = self
        else {
            return false;
        };
        if of.n != reg.n {
            return false;
        }
        if w == width {
            return wholly || !(reads.carry | reads.rest);
        }
        let zero_alone = !(reads.carry | reads.sign | reads.rest);
        written && width == Width::W32 && w == Width::W64 && zero_alone
    }
}

fn clobbers(written: &Locs, known: FlagState) -> bool
    requires { written.now.len ≤ 272 }
    ensures {
        T (not result)
        → (r : Reg) → T (has_key (gprs_of (locs_of written.now)) r.n)
        → Unsaid (known_of known) r
    }
{
    for k in 0..written.len {
        if let Loc::Gpr { reg } = written.locs[k] {
            if known.names(reg) {
                return true;
            }
        }
    }
    false
}

/// The most of what is known that stands once these locations are written.
fn kept(written: &Locs, known: FlagState) -> FlagState
    requires { written.now.len ≤ 272 }
    ensures {
        Weaker (known_of known) (known_of result)
        × ((r : Reg) → T (has_key (gprs_of (locs_of written.now)) r.n) → Unsaid (known_of result) r)
    }
{
    let of_result = known.of_result();
    let of_operands = known.of_operands();
    if !clobbers(written, known) {
        known
    } else if !clobbers(written, of_result) {
        of_result
    } else if !clobbers(written, of_operands) {
        of_operands
    } else {
        FlagState::Nothing
    }
}

/// The same for the locations that the instruction writes, where anything is known.
fn left_by(sigs: &Signatures, inst: &Inst, known: FlagState, list: &mut Locs) -> FlagState
    requires { CallFits sigs.now inst.now }
    ensures {
        Weaker (known_of known) (known_of result)
        × (FlagsStay inst.now → Follows (known_of result) inst.now (known_of result))
    }
{
    if let FlagState::Nothing = known {
        return known;
    }
    regs::writes::<X64>(sigs, inst, list);
    kept(list, known)
}

/// Whether the row after this one adds or subtracts, and so writes the flags.
fn next_sums(f: &Func, row: u32, insts: Run) -> bool
    requires { Sized f.now × (insts.first + insts.len ≤ INSTS) × (row < INSTS) }
{
    if row + 1 >= insts.first + insts.len {
        return false;
    }
    let next = f.insts[row as usize + 1];
    match next {
        Inst::Op {
            op: Op::Alu { op, .. },
        } => op == AluOp::Add || op == AluOp::Sub,
        _ => false,
    }
}

/// What a copy, and the addition or subtraction that works on it, leave known.
fn of_pair(inst: &Inst, known: FlagState, ahead: bool) -> Option<FlagState>
    ensures { FollowsIf (known_of known) inst.now result }
{
    match *inst {
        Inst::Move {
            dst: Loc::Gpr { reg: to },
            src: Loc::Gpr { reg: from },
        } if ahead && from.n != to.n => Some(FlagState::Copied { to, from }),
        Inst::Op {
            op: Op::Alu {
                op,
                w,
                dst: reg,
                src: Rm::Reg { reg: b },
            },
        } if b.n != reg.n => of_sum(op, w, reg, b, known),
        Inst::Op {
            op: Op::Set {
                cond: Cond::B,
                dst: Rm::Reg { reg },
            },
        } => of_carry(reg, known),
        Inst::Op {
            op: Op::Const { dst, value: 0 },
        } => of_zero(dst, known),
        _ => None,
    }
}

/// After `setb reg`, where no comparison or test is known.
fn of_carry(reg: Reg, known: FlagState) -> Option<FlagState>
    ensures { FollowsIf (known_of known) (Inst.Op (Op.Set Cond.B (Rm.Reg reg))) result }
{
    let (FlagState::Nothing | FlagState::Added { .. } | FlagState::Subtracted { .. }) = known else {
        return None;
    };
    Some(FlagState::Held { reg })
}

/// After a 0 goes to `zero`, where CF is known.
fn of_zero(zero: Reg, known: FlagState) -> Option<FlagState>
    ensures { FollowsIf (known_of known) (Inst.Op (Op.Const zero 0)) result }
{
    let FlagState::Held { reg } = known else {
        return None;
    };
    if reg.n == zero.n {
        return None;
    }
    Some(FlagState::Raised { reg, zero })
}

/// After `reg op= b`, where `reg` is a copy.
fn of_sum(op: AluOp, w: Width, reg: Reg, b: Reg, known: FlagState) -> Option<FlagState>
    requires { b.n ≢ reg.n }
    ensures { FollowsIf (known_of known) (Inst.Op (Op.Alu op w reg (Rm.Reg b))) result }
{
    let FlagState::Copied { to, from: a } = known else {
        return None;
    };
    if to.n != reg.n || a.n == reg.n {
        return None;
    }
    match op {
        AluOp::Add => Some(FlagState::Added { w, reg, a, b }),
        AluOp::Sub => Some(FlagState::Subtracted { w, reg, a, b }),
        _ => None,
    }
}

fn constant(imm: Imm) -> Side
    ensures { result ≡ Side.Constant (imm_val imm) }
{
    match imm {
        Imm::I8 { bits } => Side::Constant { bits: bits as u64 },
        Imm::I16 { bits } => Side::Constant { bits: bits as u64 },
        Imm::I32 { bits } => Side::Constant { bits: bits as u64 },
        Imm::I64 { value } => Side::Constant {
            bits: word::unsigned(value as i64),
        },
    }
}

fn is_logic(op: AluOp) -> bool
    ensures { T result → logic_op op ⊎ (op ≡ AluOp.Cmp) }
{
    op == AluOp::And || op == AluOp::Or || op == AluOp::Xor
}

fn result(wholly: bool, w: Width, reg: Reg) -> FlagState
    ensures { let written = true in result ≡ FlagState.Tested w reg wholly written }
{
    FlagState::Tested {
        w,
        reg,
        wholly,
        written: true,
    }
}

/// What is known after the instruction, where `otherwise` holds if it does not write the flags.
fn after(inst: &Inst, otherwise: FlagState) -> FlagState
    ensures {
        (FlagsStay inst.now → Follows (known_of otherwise) inst.now (known_of otherwise))
        → Follows (known_of otherwise) inst.now (known_of result)
    }
{
    match *inst {
        Inst::Nop | Inst::Move { .. } | Inst::Havoc { .. } | Inst::Address { .. } => otherwise,
        Inst::Call { .. } => FlagState::Nothing,
        Inst::Op { op } => if writes_flags(op) {
            written_by(op)
        } else {
            otherwise
        },
    }
}

fn compared(w: Width, a: Rm, b: Side) -> FlagState
    ensures { result ≡ compared_state w a b }
{
    match a {
        Rm::Reg { reg } => FlagState::Compared { w, a: reg, b },
        Rm::Mem { .. } => FlagState::Nothing,
    }
}

fn tested(w: Width, reg: Reg, other: Reg) -> FlagState
    ensures {
        SetBy (Op.Test w (Rm.Reg reg) other) (known_of result)
        × StateShape (Op.Test w (Rm.Reg reg) other) result
    }
{
    if reg.n != other.n {
        return FlagState::Nothing;
    }
    FlagState::Tested {
        w,
        reg,
        wholly: true,
        written: false,
    }
}

fn set_by(op: Op) -> FlagState
    ensures { SetBy op (known_of result) × StateShape op result }
{
    match op {
        Op::Alu {
            op: AluOp::Cmp,
            w,
            dst: reg,
            src: Rm::Reg { reg: b },
        } => compared(w, Rm::Reg { reg }, Side::Reg { reg: b }),
        Op::AluImm {
            op: AluOp::Cmp,
            dst,
            imm,
        } => compared(imm_width(imm), dst, constant(imm)),
        Op::Alu { op: AluOp::Cmp, .. } => FlagState::Nothing,
        Op::Alu { op: AluOp::Adc, .. } | Op::Alu { op: AluOp::Sbb, .. } => FlagState::Nothing,
        Op::Alu { op, w, dst, .. } => result(is_logic(op), w, dst),
        Op::AluImm { op: AluOp::Adc, .. } | Op::AluImm { op: AluOp::Sbb, .. } => FlagState::Nothing,
        Op::AluImm {
            op,
            dst: Rm::Reg { reg },
            imm,
        } => result(is_logic(op), imm_width(imm), reg),
        // A count that the processor masks to 0 leaves the flags.
        Op::Shift {
            op,
            s,
            dst: Rm::Reg { reg },
            count,
        } if op != ShiftOp::Rol && count as u32 % word::bits(word::width_of(s)) != 0 => {
            result(false, word::width_of(s), reg)
        }
        Op::Unary {
            op: UnaryOp::Neg,
            w,
            dst: Rm::Reg { reg },
        } => result(false, w, reg),
        Op::Test {
            w,
            a: Rm::Reg { reg },
            b,
        } => tested(w, reg, b),
        _ => FlagState::Nothing,
    }
}

/// As `set_by`, and also for what no comparison is.
fn written_by(op: Op) -> FlagState
    ensures { SetBy op (known_of result) }
{
    match op {
        Op::Bits {
            op: BitsOp::Blsr,
            s,
            dst,
            ..
        } => result(false, word::width_of(s), dst),
        _ => set_by(op),
    }
}

impl Side {
    fn same_side(self, b: Side) -> bool
        ensures { T result → self ≡ b }
    {
        match self {
            Side::Reg { reg } => match b {
                Side::Reg { reg: other } => reg.n == other.n,
                Side::Constant { .. } => false,
            },
            Side::Constant { bits } => match b {
                Side::Reg { .. } => false,
                Side::Constant { bits: other } => bits == other,
            },
        }
    }
}

/// Whether the operation is `bt reg, zero`, where CF is already that bit.
fn asks_again(op: Op, known: FlagState) -> bool
    ensures { T result → AsksAgain (known_of known) op }
{
    let FlagState::Raised { reg, zero } = known else {
        return false;
    };
    let Op::Bit {
        op: bit,
        dst,
        at,
        ..
    } = op
    else {
        return false;
    };
    let BitOp::Test = bit else {
        return false;
    };
    dst.n == reg.n && at.n == zero.n
}

/// Whether the instruction at `row` is a comparison that would change no flag that is read. Where
/// nothing is known of the flags, no comparison is redundant.
fn is_redundant(f: &Func, label: Label, row: u32, known: FlagState) -> bool
    requires { Sized f.now × BlockIn f.now label.id × (row < INSTS) }
    ensures {
        T result
        → (op : Op) × (get_or f.now.insts row Inst.Nop ≡ Inst.Op op)
          × Answered
              (known_of known)
              op
              (reads (rows_from f.now label.id (row + 1)) (end_at f.now label.id))
    }
{
    if let FlagState::Nothing = known {
        return false;
    }
    let Inst::Op { op } = f.insts[row as usize] else {
        return false;
    };
    if asks_again(op, known) {
        return flags_read(f, label, row + 1).is_within_carry();
    }
    match set_by(op) {
        FlagState::Compared { w, a, b } => {
            if known.of_operands().is_compared(w, a, b) {
                return true;
            }
            if known.carries(w, a, b) {
                return flags_read(f, label, row + 1).is_within_carry();
            }
        }
        FlagState::Tested {
            w,
            reg,
            written,
            ..
        } if !written => {
            let reads = flags_read(f, label, row + 1);
            return known.of_result().is_tested(w, reg, reads);
        }
        _ => {}
    }
    false
}
