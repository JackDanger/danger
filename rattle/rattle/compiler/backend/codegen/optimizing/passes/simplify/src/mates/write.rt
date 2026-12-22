// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Writes the function with each word in its seat.

ghost { from Rattle.equation_func.specs.Views use Opened, StateOk, entry_rows };
ghost { from Rattle.mid.specs.Grown use IsOpen, RowsGrew, Sized };
ghost { from Rattle.mid.specs.Shape use Within as Within_ };
ghost { from Rattle.mid.specs.TheConstants use BLOCKS, REGS };
ghost { from Rattle.mid.types use Func };
ghost { from Rattle.mid_flow.specs.Entries use EntriesFound };
ghost { from Rattle.mid_flow.specs.TheConstants use live_check-SET_WORDS as SET_WORDS };
ghost { from Rattle.mid_flow.specs.Tree use InOrder };
ghost { from Rattle.mid_flow.types use graph-Graph as Graph };
ghost { from Rattle.mid_func.specs.Filled use Room as Room_ };
ghost { from Rattle.simplify.specs.Kept use Good };
ghost { from Rattle.simplify.specs.View use Analyzed };

use crate::analyses::Analyses;
use crate::edit;
use crate::mates::joints::{Joint, joint_of};
use crate::mates::kinds::{counts_once, on_high_halves};
use crate::mates::{Built, Seat, Tables, line, next_line, packs};
use equation_func::Tables as Equations;
use ids::{Class, ENTRY, Label, Run};
use machine::Width;
use mid::{Both, Func, Inst, LaneOp, Operand, Reg, VectorOp};
use mid_flow::live::Live;
use mid_flow::live::entries::Row;
use mid_func::operand::{imm, is_imm, reg, same};
use mid_func::regs::Regs;
use mid_func::{build, lanes, regs};
use support::bitset::Next;

fn high_of(low: Reg) -> Reg {
    Reg { id: low.id | 1 }
}

/// Which half a line would read of a word that is in both.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Half {
    Low,
    High,
    Neither,
}

/// The register that holds the word from here on.
fn name(t: &Tables, r: Reg) -> Reg {
    match t.seat(r) {
        Seat::Low { low } => low,
        Seat::High { low } => high_of(low),
        Seat::Own | Seat::Both { .. } => r,
    }
}

fn named(t: &Tables, a: Operand, half: Half) -> Operand {
    if let Operand::Reg { reg: r } = a {
        if let Seat::Both { low } = t.seat(r) {
            return match half {
                Half::Low => reg(low),
                Half::High => reg(high_of(low)),
                Half::Neither => a,
            };
        }
        return reg(name(t, r));
    }
    a
}

/// `a` as this half of a register whose other half is `other`.
fn beside(t: &Tables, a: Operand, half: Half, other: Operand) -> Operand {
    if let Operand::Reg { reg: x } = a {
        if let Operand::Reg { reg: y } = other {
            match half {
                Half::Low => {
                    if let Some(low) = t.built_of(x, y) {
                        return reg(low);
                    }
                }
                Half::High => {
                    if let Some(low) = t.built_of(y, x) {
                        return reg(high_of(low));
                    }
                }
                Half::Neither => {}
            }
        }
    }
    named(t, a, half)
}

/// The half to read for the `own` half of a pair. Where the word above is a low half, the word
/// below comes from a high half.
fn under(t: &Tables, own: Half, above: Operand) -> Half {
    if let Half::Low = own {
        if let Operand::Reg { reg } = above {
            if let Seat::Low { .. } = t.seat(reg) {
                return Half::High;
            }
        }
    }
    own
}

/// The same for the word `a`, unless a pair was built of it and the word above.
fn under_unless_built(t: &Tables, own: Half, a: Operand, above: Operand) -> Half {
    if let (Operand::Reg { reg: x }, Operand::Reg { reg: y }) = (a, above) {
        if t.built_of(x, y).is_some() {
            return own;
        }
    }
    under(t, own, above)
}

/// The line of lanes, as the `own` half of a pair whose other line is `mate`.
fn lanes(t: &Tables, inst: Inst, own: Half, mate: Inst) -> Inst {
    let Inst::Lanes {
        op,
        w,
        dst,
        lhs,
        rhs,
    } = inst
    else {
        return inst;
    };
    let mut left = own;
    let mut right = own;
    let mut by_left = lhs;
    let mut by_right = rhs;
    if let Inst::Lanes { lhs: a, rhs: b, .. } = mate {
        by_left = a;
        by_right = b;
        left = under_unless_built(t, own, lhs, a);
        right = under_unless_built(t, own, rhs, b);
    }
    if packs(op) {
        left = Half::Low;
        right = Half::High;
        by_left = rhs;
        by_right = lhs;
    }
    if counts_once(op) {
        right = Half::Neither;
    }
    if let LaneOp::Lookup { high } = op {
        left = if high { Half::High } else { Half::Low };
    }
    if let LaneOp::Slide { .. } = op {
        left = Half::Neither;
        right = Half::Neither;
        if let (Half::Low, Half::High) = (own, under(t, own, rhs)) {
            left = Half::High;
        }
    }
    if let LaneOp::Vector { op: zip } = op {
        let extends = lanes::on_high_half(zip).is_some() || lanes::is_on_high_half(zip);
        if extends || zip == VectorOp::ZipHigh || on_high_halves(op).is_some() {
            let high = t.is_high(lhs) || t.is_high(rhs);
            left = if high { Half::High } else { Half::Low };
            right = left;
        }
    }
    Inst::Lanes {
        op,
        w,
        dst: name(t, dst),
        lhs: beside(t, lhs, left, by_left),
        rhs: beside(t, rhs, right, by_right),
    }
}

/// The two words where they sit, or in the pair that was built of them.
fn both(t: &Tables, x: Both) -> Both {
    if x.low.id == x.high.id {
        if let Seat::Both { low } = t.seat(x.low) {
            let high = high_of(low);
            return Both { low, high };
        }
    }
    if let Some(low) = t.built_of(x.low, x.high) {
        let high = high_of(low);
        return Both { low, high };
    }
    Both {
        low: name(t, x.low),
        high: name(t, x.high),
    }
}

fn half_of(seat: Seat) -> Half {
    match seat {
        Seat::Low { .. } => Half::Low,
        Seat::High { .. } => Half::High,
        Seat::Own | Seat::Both { .. } => Half::Neither,
    }
}

/// Two numbers go as they are, so that the pool may hold them side by side.
fn built_from(t: &Tables, built: Built) -> (Operand, Operand) {
    if built.numbers.are_known {
        return (imm(built.numbers.low), imm(built.numbers.high));
    }
    (
        reg(name(t, built.words.low)),
        reg(name(t, built.words.high)),
    )
}

/// The copies that follow the line which writes `r`. `src` holds what `r` holds.
fn copy_to_halves(out: &mut Func, t: &Tables, r: Reg, src: Operand)
    requires { Sized out.old }
    ensures { Sized out.new × RowsGrew out.old out.new }
{
    if let Seat::Both { low } = t.seat(r) {
        build::push(out, Inst::Move { dst: low, src });
        let dst = high_of(low);
        build::push(out, Inst::Move { dst, src });
    }
    for k in 0..t.built_len() {
        let built = t.built[k];
        if built.last.id == r.id {
            let (low, high) = built_from(t, built);
            move_pair(out, built.low, low, high);
        }
    }
}

/// The move in the block to the register that sits in the high half of `low`.
fn mate_move(f: &Func, t: &Tables, insts: Run, low: Reg) -> Operand
    requires { Sized f.now × Within_ insts f.now.ninsts }
{
    for row in insts.first..insts.first + insts.len {
        if let Inst::Move { dst, src } = line(f, row) {
            if let Seat::High { low: of } = t.seat(dst) {
                if of.id == low.id {
                    return named(t, src, Half::High);
                }
            }
        }
    }
    reg(high_of(low))
}

fn has_low_move(f: &Func, t: &Tables, insts: Run, low: Reg) -> bool
    requires { Sized f.now × Within_ insts f.now.ninsts }
{
    for row in insts.first..insts.first + insts.len {
        if let Inst::Move { dst, .. } = line(f, row) {
            if let Seat::Low { low: of } = t.seat(dst) {
                if of.id == low.id {
                    return true;
                }
            }
        }
    }
    false
}

fn move_pair(out: &mut Func, low: Reg, a: Operand, b: Operand)
    requires { Sized out.old }
    ensures { Sized out.new × RowsGrew out.old out.new }
{
    build::push(out, Inst::Move { dst: low, src: a });
    let dst = high_of(low);
    build::push(out, Inst::Move { dst, src: b });
}

/// The word that is cheapest to move along with `src` to a high half.
fn below(t: &Tables, src: Operand) -> Operand {
    if let Operand::Reg { reg: r } = src {
        if let Seat::High { low } = t.seat(r) {
            return reg(low);
        }
    }
    named(t, src, Half::Low)
}

/// A move to a half goes with the move to the other half, where the low one stood.
fn write_move(f: &Func, out: &mut Func, t: &Tables, insts: Run, dst: Reg, src: Operand)
    requires { Sized f.now × Within_ insts f.now.ninsts × Sized out.old }
    ensures { Sized out.new × RowsGrew out.old out.new }
{
    match t.seat(dst) {
        Seat::Low { low } => {
            let high = mate_move(f, t, insts, low);
            move_pair(out, low, named(t, src, Half::Low), high);
        }
        Seat::High { low } => {
            if !has_low_move(f, t, insts, low) {
                let beside = if t.word(low).is_idle {
                    below(t, src)
                } else {
                    reg(low)
                };
                move_pair(out, low, beside, named(t, src, Half::High));
            }
        }
        Seat::Own | Seat::Both { .. } => {
            let src = named(t, src, Half::Neither);
            build::push(out, Inst::Move { dst, src });
        }
    }
    let held = if is_imm(src) { src } else { reg(dst) };
    copy_to_halves(out, t, dst, held);
}

/// A half has no store of one or two bytes.
fn stores_a_half(w: Width) -> bool {
    matches!(w, Width::W32 | Width::W64)
}

/// The half that a store reads of a word that is in both: that of its place in a pair of stores.
fn store_half(f: &Func, insts: Run, row: u32, after_low: bool) -> Half
    requires { Sized f.now × Within_ insts f.now.ninsts × (row < f.now.ninsts) }
{
    if after_low {
        return Half::High;
    }
    let end = insts.first + insts.len;
    let next = next_line(f, row + 1, end);
    if next < end {
        if let Joint::Stores = joint_of(line(f, row), line(f, next)) {
            return Half::Low;
        }
    }
    Half::Neither
}

/// What a store reads, as this half of a pair with the line before it or the next.
fn stored(t: &Tables, src: Operand, half: Half, before: Inst, next: Inst) -> Operand {
    let mate = if let Half::Low = half { next } else { before };
    match mate {
        Inst::Store { src: other, .. } => beside(t, src, half, other),
        _ => named(t, src, half),
    }
}

/// What a store of a run reads in place of its number. The run's first row fills the register.
fn filled(out: &mut Func, t: &Tables, row: u32, src: Operand, half: Half) -> Operand
    requires { Sized out.old }
    ensures { Sized out.new × RowsGrew out.old out.new }
{
    let Operand::Imm { .. } = src else {
        return src;
    };
    let Some(run) = t.fills.at(row) else {
        return src;
    };
    if row == run.first {
        move_pair(out, run.low, src, src);
    }
    match half {
        Half::Low | Half::Neither => reg(run.low),
        Half::High => reg(high_of(run.low)),
    }
}

/// Copies each listed word that sits in a half to its own register.
fn copy_out(out: &mut Func, t: &Tables, list: &Regs)
    requires { Sized out.old × Room_ list.now }
    ensures { Sized out.new × RowsGrew out.old out.new }
{
    for k in 0..list.len {
        let dst = list.regs[k];
        if !t.stays(dst) {
            let src = reg(name(t, dst));
            build::push(out, Inst::Move { dst, src });
        }
    }
}

/// A line that reads no half. What it writes may go to both halves.
fn write_plain(f: &Func, out: &mut Func, t: &Tables, row: u32, list: &mut Regs)
    requires { Good f.now × (row < f.now.ninsts) × Sized out.old × Room_ list.old }
    ensures { Sized out.new × Room_ list.new × RowsGrew out.old out.new }
{
    regs::reads(f, &f.insts[row as usize], list);
    copy_out(out, t, list);
    edit::copy_insts(f, out, Run { first: row, len: 1 });
    regs::writes(f, &f.insts[row as usize], list);
    for k in 0..list.len {
        copy_to_halves(out, t, list.regs[k], reg(list.regs[k]));
    }
}

/// How far a line looks for another that reads the same high half.
const NEAR: u32 = 4;

/// The word in a high half that was last copied to its own register, for lines that work alone.
#[derive(Clone, Copy)]
struct Lowered {
    word: Option<Reg>,
}

fn reads_of(inst: Inst, word: Reg) -> u32 {
    match inst {
        Inst::Lanes { lhs, rhs, .. } => same(lhs, reg(word)) as u32 + same(rhs, reg(word)) as u32,
        _ => 0,
    }
}

/// Whether the first lines of the run read the word alone more than once.
fn is_read_again(f: &Func, t: &Tables, rows: Run, word: Reg) -> bool {
    let mut reads = 0u32;
    for k in 0..rows.len.min(NEAR) {
        let inst = line(f, rows.first.saturating_add(k));
        if let Inst::Lanes { dst, .. } = inst
            && t.stays(dst)
        {
            reads = reads.saturating_add(reads_of(inst, word));
        }
    }
    reads > 1
}

impl Lowered {
    /// Only lines on lanes leave the copy standing.
    fn pass(&mut self, inst: Inst) {
        let stands = match (inst, self.word) {
            (Inst::Lanes { dst, .. }, Some(word)) => dst.id != word.id,
            _ => matches!(inst, Inst::Nop),
        };
        if !stands {
            self.word = None;
        }
    }

    fn operand(
        &mut self,
        f: &Func,
        out: &mut Func,
        t: &Tables,
        rows: Run,
        a: Operand,
        named: Operand,
    ) -> Operand
        requires { Sized out.old }
        ensures { Sized out.new × RowsGrew out.old out.new }
    {
        let Operand::Reg { reg: word } = a else {
            return named;
        };
        if matches!(self.word, Some(own) if own.id == word.id) {
            return a;
        }
        if !matches!(t.seat(word), Seat::High { .. }) || !is_read_again(f, t, rows, word) {
            return named;
        }
        let copy = Inst::Move {
            dst: word,
            src: named,
        };
        build::push(out, copy);
        self.word = Some(word);
        a
    }

    /// The first line of the run, which `named` is with the halves' names.
    fn line(&mut self, f: &Func, out: &mut Func, t: &Tables, rows: Run, named: Inst) -> Inst
        requires { Sized out.old }
        ensures { Sized out.new × RowsGrew out.old out.new }
    {
        let (
            Inst::Lanes {
                dst: own,
                lhs,
                rhs,
                ..
            },
            Inst::Lanes {
                op,
                w,
                dst,
                lhs: x,
                rhs: y,
            },
        ) = (line(f, rows.first), named)
        else {
            return named;
        };
        if !matches!(half_of(t.seat(own)), Half::Neither) {
            return named;
        }
        let lhs = self.operand(f, out, t, rows, lhs, x);
        let rhs = self.operand(f, out, t, rows, rhs, y);
        Inst::Lanes {
            op,
            w,
            dst,
            lhs,
            rhs,
        }
    }
}

fn write_block(f: &Func, out: &mut Func, t: &Tables, b: Label, list: &mut Regs)
    requires {
        Good f.now × (b.id < f.now.nblocks) × Sized out.old × Room_ list.old × IsOpen out.old b.id
    }
    ensures { Sized out.new × Room_ list.new }
{
    let insts = f.blocks[b.id as usize].insts;
    let end = insts.first + insts.len;
    let mut after_low = false;
    let mut before = Inst::Nop;
    let mut lowered = Lowered { word: None };
    for row in insts.first..end {
        let inst = line(f, row);
        lowered.pass(inst);
        match inst {
            Inst::Nop => {}
            Inst::Move { dst, src } => write_move(f, out, t, insts, dst, src),
            Inst::Lanes { dst, .. } => {
                let own = half_of(t.seat(dst));
                let mate = match own {
                    Half::Low => line(f, next_line(f, row + 1, end)),
                    _ => before,
                };
                let named = lanes(t, inst, own, mate);
                let rest = Run {
                    first: row,
                    len: end.saturating_sub(row),
                };
                let whole = lowered.line(f, out, t, rest, named);
                build::push(out, whole);
                copy_to_halves(out, t, dst, reg(dst));
                before = inst;
            }
            Inst::Block {
                op,
                high,
                dst,
                a,
                b,
                c,
            } => {
                let named = Inst::Block {
                    op,
                    high,
                    dst: name(t, dst),
                    a: both(t, a),
                    b: both(t, b),
                    c: both(t, c),
                };
                build::push(out, named);
                copy_to_halves(out, t, dst, reg(dst));
            }
            Inst::Store { w, addr, src } if stores_a_half(w) => {
                let half = store_half(f, insts, row, after_low && !t.fills.starts_at(row));
                let next = line(f, next_line(f, row + 1, end));
                let src = filled(out, t, row, stored(t, src, half, before, next), half);
                build::push(out, Inst::Store { w, addr, src });
                before = inst;
                after_low = match half {
                    Half::Low => true,
                    _ => false,
                };
            }
            Inst::Load { w, dst, addr } => {
                let to = name(t, dst);
                build::push(out, Inst::Load { w, dst: to, addr });
                copy_to_halves(out, t, dst, reg(dst));
            }
            Inst::Havoc { dst } => {
                build::push(out, Inst::Havoc { dst: name(t, dst) });
                copy_to_halves(out, t, dst, reg(dst));
            }
            _ => write_plain(f, out, t, row, list),
        }
    }
    regs::term_reads(f, &f.blocks[b.id as usize].term, list);
    copy_out(out, t, list);
    let term = edit::copy_term(f, out, f.blocks[b.id as usize].term);
    build::end(out, b, term);
}

fn propose_built(t: &Tables, eq: &mut Equations, b: Label, old: Reg)
    requires { (b.id < BLOCKS) × Opened eq.old.entries b.id }
    ensures { Opened eq.new.entries b.id × (eq.new.state ≡ eq.old.state) }
{
    for k in 0..t.built_len() {
        let built = t.built[k];
        if built.words.low.id == old.id {
            check_rename::propose(eq, b, old, built.low);
        }
        if built.words.high.id == old.id {
            check_rename::propose(eq, b, old, high_of(built.low));
        }
    }
}

fn is_built_from(t: &Tables, r: Reg) -> bool {
    for k in 0..t.built_len() {
        let built = t.built[k];
        if built.words.low.id == r.id || built.words.high.id == r.id || built.last.id == r.id {
            return true;
        }
    }
    false
}

/// A word that stays alone keeps its name in every block, so the check is told once.
pub fn propose_kept(t: &Tables, live: &mut Live, eq: &mut Equations)
    requires { (g : Graph) × (f : Func) × EntriesFound live.old g f }
    ensures {
        ((g : Graph) (f : Func) → EntriesFound live.old g f → EntriesFound live.new g f)
        × (eq.new.entries ≡ eq.old.entries)
        × (eq.new.state ≡ eq.old.state)
    }
{
    for number in 0..live.count {
        let old = live.numbered[number];
        if matches!(t.seat(old), Seat::Own)
            && !is_built_from(t, old)
            && check_rename::propose_steady(eq, old, old)
        {
            live.leave_out(number / 64, 1 << (number % 64));
        }
    }
}

/// What the function starts with is copied to its halves at the entry.
fn enter_one(out: &mut Func, t: &Tables, eq: &mut Equations, b: Label, old: Reg)
    requires { (b.id < BLOCKS) × Sized out.old × IsOpen out.old b.id × Opened eq.old.entries b.id }
    ensures {
        Sized out.new
        × IsOpen out.new b.id
        × Opened eq.new.entries b.id
        × (eq.new.state ≡ eq.old.state)
    }
{
    check_rename::propose(eq, b, old, name(t, old));
    if b.id == ENTRY.id {
        return copy_to_halves(out, t, old, reg(old));
    }
    if let Seat::Both { low } = t.seat(old) {
        check_rename::propose(eq, b, old, low);
        check_rename::propose(eq, b, old, high_of(low));
    }
    propose_built(t, eq, b, old);
}

fn enter_row(out: &mut Func, live: &Live, t: &Tables, eq: &mut Equations, b: Label, row: Row)
    requires {
        (b.id < BLOCKS)
        × Sized out.old
        × IsOpen out.old b.id
        × Opened eq.old.entries b.id
        × (live.now.count ≤ REGS)
        × (row.word < SET_WORDS)
    }
    ensures {
        Sized out.new
        × IsOpen out.new b.id
        × Opened eq.new.entries b.id
        × (eq.new.state ≡ eq.old.state)
    }
{
    let mut from = 0;
    while let Next::Member { x } = row.next_from(from) {
        if x as usize >= live.count {
            return;
        }
        enter_one(out, t, eq, b, live.numbered[x as usize]);
        from = x + 1;
    }
}

/// Proposes the block's equations, while there is room for them.
fn enter(out: &mut Func, a: &Analyses, t: &Tables, eq: &mut Equations, b: Label)
    requires {
        Sized out.old
        × ((f : Func) × Good f × Analyzed a.now f × EntriesFound a.now.live a.now.graph f)
        × InOrder a.now.graph b.id
        × StateOk eq.old.state
        × (eq.old.entries.len ≤ entry_rows)
    }
    ensures {
        Sized out.new
        × StateOk eq.new.state
        × (eq.new.entries.len ≤ entry_rows)
        × IsOpen out.new b.id
    }
{
    build::start(out, b);
    check_rename::open(eq, b);
    let mut link = a.live.first_row(&a.graph, b);
    while link != 0 && !eq.entries.is_full() {
        let row = a.live.entries.row(link);
        enter_row(out, &a.live, t, eq, b, row);
        link = row.next;
    }
}

pub fn function(
    f: &Func,
    out: &mut Func,
    a: &Analyses,
    t: &Tables,
    eq: &mut Equations,
    list: &mut Regs,
)
    requires {
        Good f.now
        × Sized out.old
        × Analyzed a.now f.now
        × EntriesFound a.now.live a.now.graph f.now
        × StateOk eq.old.state
        × Room_ list.old
        × (eq.old.entries.len ≡ 0)
    }
    ensures { Sized out.new × StateOk eq.new.state }
{
    edit::begin(f, out);
    edit::name_blocks(f, out);
    if f.nregs % 2 == 1 {
        build::fresh(out, Class::Float);
    }
    for counter in (f.nregs as u32 + 1) / 2..t.pairs_end() {
        build::fresh(out, Class::Low);
        build::fresh(out, Class::High);
    }
    for i in 0..a.graph.norder {
        let block = a.graph.order[i];
        enter(out, a, t, eq, block);
        write_block(f, out, t, block, list);
    }
}
