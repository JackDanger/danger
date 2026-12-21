// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The search for loads that would wait. A processor hands a load what a recent store wrote only
//! where that one store holds all that the load reads. Else it waits. Nothing rests on the answer.

ghost { from Rattle.mid.specs.TheConstants use BLOCKS, INSTS };
ghost { from Rattle.mid_flow.specs.Flow use len_at };
ghost { from Rattle.mid_flow.specs.Tree use InOrder };
ghost { from Rattle.shallow.specs.Levels use Descends };
ghost { from Rattle.simplify.specs.Bounds.Climbing use AreIn, Climbed };
ghost {
  from Rattle.simplify.specs.TheConstants use
    walk-memory-blocked-MAX_DEPTH as MAX_DEPTH, walk-memory-blocked-MAX_WAYS as MAX_WAYS,
    walk-memory-blocked-WATCHED as WATCHED
};
ghost { from Rattle.simplify.specs.Walk.Told use WalkOk };
ghost { from Rattle.simplify.specs.Walk.Told.Seeing use Sees, comparing, depths };
ghost { from Rattle.stack.specs.Machine use lifted };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Widths use FitsSigned as SFits, w32 };

mod batches;

use crate::analyses::Analyses;
use crate::analyses::climb::Climb;
use crate::blocks::{in_order, input_in};
use crate::edit::{Written, written_by};
use crate::link::Link;
use crate::ssa::roles::{Role, Roles};
use crate::walk::state::Walk;
use crate::walk::tables::values::Values;
use batches::{copy_waits, waiting_batch};
use expand::parted::{ALL_BATCHES, Batches, MAX_PARTED};
use ids::{Class, Label, Run};
use mid::{Addr, BLOCKS, Base, Func, INSTS, Index, Inst, MAX_COPY, Operand, REGS, Reg, Term};
use mid_func::operand::{imm, reg, same, same_addr, same_start};
use shallow::{FixedStack, Nested};
use stack::Step;
use support::{run, word};

/// A function in SSA form, as far as a walk has written it, with what the walk knows of it.
#[derive(Drop)]
pub struct Sight<'a> {
    pub f: &'a Func,
    pub analyses: &'a Analyses,
    pub roles: &'a Roles,
    pub values: &'a Values,
    pub walked: &'a [bool; BLOCKS],
    /// How many registers and blocks those two tables know.
    pub known: (usize, usize),
}

/// The `len` bytes from `addr` on.
#[derive(Clone, Copy)]
pub struct Range {
    pub addr: Addr,
    pub len: u32,
}

/// How much of a range the last write to it holds.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Held {
    /// No recent write was found.
    Unseen,
    Part,
    /// The same, by a loop that has ended.
    PartByLoop,
    Whole,
}

/// How many lines back a write counts as recent. A move counts as none and each block as one, and
/// the ways into a join share what is left.
const MAX_BEHIND: u32 = 64;

/// The most rows of one block that are read, moves among them.
const MAX_ROWS: u32 = 256;

/// How many joins the search passes, and how many ways into each it follows.
const MAX_JOINS: usize = 4;

const MAX_WAYS: u32 = 4;

/// How far two addresses are traced back to see whether they are computed alike.
const MAX_DEPTH: usize = 5;

/// The rows of a block that has been written, or none.
fn rows_of(f: &Func, b: Label) -> Run
    ensures { result.first + result.len ≤ INSTS }
{
    let insts = f.blocks[b.id as usize % BLOCKS].insts;
    if run::within(insts, INSTS) {
        insts
    } else {
        run::EMPTY
    }
}

impl Sight<'_> {
    fn ways_into(&self, b: Label) -> u32
        requires { Sees self.now }
        ensures {
            (result ≤ len_at self.now.analyses.now.graph b.id)
            × (result ≤ MAX_WAYS)
            × (0 < result → InOrder self.now.analyses.now.graph b.id)
        }
    {
        if !in_order(&self.analyses.graph, b) {
            return 0;
        }
        let ways = self.analyses.graph.npreds(b);
        if ways < MAX_WAYS { ways } else { MAX_WAYS }
    }

    /// The instruction that wrote the operand, as `def` says. Rows may have moved since the walk,
    /// and one past the last holds what another function left.
    fn def_of(&self, x: Operand) -> Inst
        requires { Sees self.now }
    {
        let Operand::Reg { reg } = x else {
            return Inst::Nop;
        };
        if reg.id as usize >= REGS || reg.id as usize >= self.known.0 {
            return Inst::Nop;
        }
        let Link::Row { row } = self.values.writer[reg.id as usize] else {
            return Inst::Nop;
        };
        if row as usize >= self.f.ninsts {
            return Inst::Nop;
        }
        let inst = self.f.insts[row as usize];
        match written_by(&inst) {
            Written::One { dst } if dst.id == reg.id => inst,
            _ => Inst::Nop,
        }
    }

    /// Whether the edge's source is written, and the edge does not close a loop.
    fn is_way(&self, from: Label, to: Label) -> bool
        requires {
            Sees self.now
            × InOrder self.now.analyses.now.graph from.id
            × InOrder self.now.analyses.now.graph to.id
        }
    {
        let at = from.id as usize;
        at < self.known.1 && self.walked[at] && !self.analyses.dom.dominates(to, from)
    }
}

/// Two values, and how far they may be traced back.
#[derive(Clone, Copy)]
pub struct Pair(Operand, Operand, usize);

/// What else has to be alike, or the inputs of a phi register that may be instead.
#[derive(Clone, Copy)]
pub enum Rest {
    And(Pair),
    Or {
        phi: Reg,
        first: u32,
        y: Operand,
        depth: usize,
    },
}

/// The bases and the indexes, which have to be alike. What both addresses lack counts as 0.
fn starts(a: Addr, b: Addr, depth: usize) -> Option<(Pair, Pair)>
    ensures { IfSome result λ it. (it.0.field-2 ≡ depth) × (it.1.field-2 ≡ depth) }
{
    let bases = match (a.base, b.base) {
        (Base::Area, Base::Area) => Pair(imm(0), imm(0), depth),
        (Base::Reg { reg: x }, Base::Reg { reg: y }) => Pair(reg(x), reg(y), depth),
        _ => return None,
    };
    let indexes = match (a.index, b.index) {
        (Index::None, Index::None) => Pair(imm(0), imm(0), depth),
        (Index::Scaled { reg: x, scale }, Index::Scaled { reg: y, scale: by }) if scale == by => {
            Pair(reg(x), reg(y), depth)
        }
        _ => return None,
    };
    Some((bases, indexes))
}

/// Whether a way into its block, from `first` on, gives the phi register a value like `y`.
fn takes_alike(s: &Sight, phi: Reg, first: u32, y: Operand, depth: usize) -> Step<Pair, Rest, bool>
    requires { Sees s.now }
    ensures { Descends depths (depth + 1) (MAX_WAYS - first) result }
{
    let Role::Phi { block, .. } = s.roles.of[phi.id as usize % REGS] else {
        return Step::Done(false);
    };
    for nth in first..s.ways_into(block) {
        let from = s.analyses.graph.pred(block, nth);
        if !s.is_way(from, block) {
            continue;
        }
        if let Some(input) = input_in(s.f, rows_of(s.f, from), phi) {
            let others = Rest::Or {
                phi,
                first: nth + 1,
                y,
                depth,
            };
            return Step::Call(Pair(input, y, depth), others);
        }
    }
    Step::Done(false)
}

/// The steps of `are_alike`.
#[derive(Drop)]
pub struct Alike<'s, 'a>(&'s Sight<'a>);

impl Nested<Pair> for Alike<'_, '_> {
    type Frame = Rest;

    type Value = bool;

    ghost contract = { lifted comparing };

    ghost levels = { depths };

    #[inline]
    fn start(&mut self, pair: Pair) -> Step<Pair, Rest, bool> {
        let Pair(x, y, depth) = pair;
        if same(x, y) {
            return Step::Done(true);
        }
        if depth == 0 {
            return Step::Done(false);
        }
        match (self.0.def_of(x), self.0.def_of(y)) {
            (
                Inst::Move {
                    src: Operand::Reg { reg: phi },
                    ..
                },
                _,
            ) => takes_alike(self.0, phi, 0, y, depth - 1),
            (
                _,
                Inst::Move {
                    src: Operand::Reg { reg: phi },
                    ..
                },
            ) => takes_alike(self.0, phi, 0, x, depth - 1),
            (Inst::Lea { addr: a, .. }, Inst::Lea { addr: b, .. })
            | (Inst::Load { addr: a, .. }, Inst::Load { addr: b, .. })
                if a.disp == b.disp => {
                match starts(a, b, depth - 1) {
                    Some((bases, indexes)) => Step::Call(bases, Rest::And(indexes)),
                    None => Step::Done(false),
                }
            }
            (
                Inst::Bin { op, lhs, rhs, .. },
                Inst::Bin {
                    op: other,
                    lhs: left,
                    rhs: right,
                    ..
                },
            ) if op == other => {
                Step::Call(
                    Pair(lhs, left, depth - 1),
                    Rest::And(Pair(rhs, right, depth - 1)),
                )
            }
            _ => Step::Done(false),
        }
    }

    #[inline]
    fn resume(&mut self, rest: Rest, are_alike: bool) -> Step<Pair, Rest, bool> {
        match rest {
            Rest::And(pair) if are_alike => Step::Tail(pair),
            Rest::Or {
                phi,
                first,
                y,
                depth,
            } if !are_alike => takes_alike(self.0, phi, first, y, depth),
            _ => Step::Done(are_alike),
        }
    }
}

/// Whether the two look to hold one value: they are computed or loaded in the same way.
fn are_alike(s: &Sight, pair: Pair) -> bool
    requires { Sees s.now × (pair.field-2 ≤ MAX_DEPTH) }
{
    shallow::run(&mut Alike(s), pair, FixedStack::<_, MAX_DEPTH>::new())
}

/// Whether the two addresses look to differ in the displacement alone.
fn start_alike(s: &Sight, a: Addr, b: Addr) -> bool
    requires { Sees s.now }
{
    match starts(a, b, MAX_DEPTH) {
        Some((bases, indexes)) => are_alike(s, bases) && are_alike(s, indexes),
        None => false,
    }
}

/// The widest piece in which a copy moves the first of `left` bytes.
pub fn piece_of(left: u32) -> u32
    ensures { (1 ≤ result) × (result ≤ 16) × (0 < left → result ≤ left) }
{
    let mut piece = 16;
    while piece > left && piece > 1 {
        piece /= 2;
    }
    piece
}

impl Range {
    fn start(self) -> i64
        ensures { SFits w32 result }
    {
        self.addr.disp as i64
    }

    fn end(self) -> i64 {
        self.start() + self.len as i64
    }

    fn meets(self, other: Range) -> bool {
        self.start() < other.end() && other.start() < self.end()
    }

    fn holds(self, other: Range) -> bool {
        self.start() <= other.start() && other.end() <= self.end()
    }

    /// Whether one piece of a copy to this range holds the other. A long copy counts as one piece.
    fn holds_in_a_piece(self, other: Range) -> bool {
        if self.len > MAX_COPY {
            return self.holds(other);
        }
        let mut done = 0;
        while done < self.len {
            let piece = piece_of(self.len - done);
            let start = self.start() + done as i64;
            if start <= other.start() && other.end() <= start + piece as i64 {
                return true;
            }
            done += piece;
        }
        false
    }
}

/// How much of the range the line writes at once.
fn held_by(s: &Sight, inst: Inst, read: Range) -> Held
    requires { Sees s.now }
{
    let written = match inst {
        Inst::Store { w, addr, .. } => Range {
            addr,
            len: word::bytes(w),
        },
        Inst::Copy { dst, len, .. } => Range { addr: dst, len },
        _ => return Held::Unseen,
    };
    if !written.meets(read) || !start_alike(s, read.addr, written.addr) {
        Held::Unseen
    } else if written.holds_in_a_piece(read) {
        Held::Whole
    } else {
        Held::Part
    }
}

/// How many lines a call counts as. It may be short, and stores to the frame still on their way.
const CALL: u32 = 32;

fn stores_number(inst: Inst) -> bool {
    matches!(inst, Inst::Store { src: Operand::Imm { .. }, .. })
}

/// The last write to the range in the rows, unless the search goes on before them. Outside the
/// frame it ends at a call. A callee is taken to write over numbers that were stored for it.
fn last_row(s: &Sight, read: Range, insts: Run, lines: &mut u32) -> Option<Held>
    requires { Sees s.now × (insts.first + insts.len ≤ INSTS) }
    ensures { lines.new ≤ lines.old }
{
    let (mut left, in_frame) = (insts.len, matches!(read.addr.base, Base::Area));
    let mut past_call = false;
    while left > 0 && *lines > 0 {
        if insts.len - left == MAX_ROWS {
            return Some(Held::Unseen);
        }
        left -= 1;
        let inst = s.f.insts[(insts.first + left) as usize];
        match inst {
            Inst::Nop | Inst::Move { .. } => continue,
            Inst::Call { .. } if *lines > CALL && in_frame => {
                (*lines, past_call) = (*lines - CALL, true);
            }
            Inst::Call { .. } => return Some(Held::Unseen),
            _ => *lines -= 1,
        }
        let held = held_by(s, inst, read);
        if held != Held::Unseen {
            let is_blank = past_call && stores_number(inst);
            return Some(if is_blank { Held::Unseen } else { held });
        }
    }
    past_call.then_some(Held::Unseen)
}

/// The same in the rows, which begin block `b`, or on the way to them. At a join it adds the ways
/// in, each with its share of the lines, if the search goes on. The load lies in `depth` loops.
fn last_in(
    s: &Sight,
    read: Range,
    b: Label,
    insts: Run,
    mut lines: u32,
    depth: u8,
    joins: &mut Climb<u32, MAX_JOINS>,
) -> Held
    requires {
        Sees s.now
        × (b.id < BLOCKS)
        × (insts.first + insts.len ≤ INSTS)
        × AreIn s.now.analyses.now.graph joins.old.joins
    }
    ensures {
        Climbed s.now.analyses.now.graph joins.old.joins joins.old.left joins.new.joins
          joins.new.left
    }
{
    let mut at = b;
    let mut rows = insts;
    loop {
        if let Some(held) = last_row(s, read, rows, &mut lines) {
            if held == Held::Part && s.analyses.loops.depth[at.id as usize] > depth {
                return Held::PartByLoop;
            }
            return held;
        }
        let ways = s.ways_into(at);
        if lines == 0 || ways == 0 || (ways > 1 && !joins.may_enter()) {
            return Held::Unseen;
        }
        // What was written before a loop has reached memory once the loop has run, so nothing waits.
        if s.analyses.loops.is_head[at.id as usize] {
            return Held::Whole;
        }
        lines = (lines - 1) / ways;
        if ways > 1 {
            joins.enter(at, ways, lines);
            return Held::Unseen;
        }
        let from = s.analyses.graph.pred(at, 0);
        if !s.is_way(from, at) {
            return Held::Unseen;
        }
        at = from;
        rows = rows_of(s.f, from);
    }
}

/// Whether a load of the range after the rows, which begin block `b`, would wait. One way that
/// wrote the range whole speaks for a loop that wrote it in parts, which is often the slow way or
/// takes what is left. For less than a vector it speaks for all ways.
pub fn waits(s: &Sight, read: Range, b: Label, insts: Run) -> bool
    requires { Sees s.now × (b.id < BLOCKS) × (insts.first + insts.len ≤ INSTS) }
{
    let depth = s.analyses.loops.depth[b.id as usize];
    let mut joins = Climb::new();
    let mut held = last_in(s, read, b, insts, MAX_BEHIND, depth, &mut joins);
    let (mut part, mut by_loop, mut whole) = (false, false, false);
    loop {
        part |= held == Held::Part;
        by_loop |= held == Held::PartByLoop;
        let Some(way) = joins.next(&s.analyses.graph) else {
            return (part && (!whole || read.len >= VECTOR)) || (by_loop && !whole);
        };
        held = Held::Unseen;
        if s.is_way(way.from, way.to) {
            let rows = rows_of(s.f, way.from);
            held = last_in(s, read, way.from, rows, way.value, depth, &mut joins);
            whole |= held == Held::Whole;
        }
    }
}

/// The same where the walk stands.
pub fn waits_now(w: &Walk, read: Range) -> bool
    requires { WalkOk w.now }
{
    let s = Sight {
        f: w.out,
        analyses: w.analyses,
        roles: w.roles,
        values: &w.t.values,
        walked: &w.t.edges.walked,
        known: (REGS, BLOCKS),
    };
    let first = s.f.blocks[w.block.id as usize].insts.first as usize;
    first <= s.f.ninsts && waits(&s, read, w.block, run::from(first, s.f.ninsts))
}

/// How many rows of a block are looked through for a read of what a copy wrote.
const MAX_AHEAD: u32 = 24;

/// A copy goes by words for such a read if it writes at most this many bytes, into the frame.
const MAX_READ_COPY: u32 = 16;

/// The bytes of a vector register.
const VECTOR: u32 = 16;

/// Whether a row before any call loads a part of the range into an integer register, or reads more
/// than the range at once.
fn reads(s: &Sight, to: Range, rows: Run) -> bool
    requires { Sees s.now × (rows.first + rows.len ≤ INSTS) }
{
    for row in rows.first..rows.first + rows.len {
        match s.f.insts[row as usize] {
            Inst::Call { .. } => return false,
            Inst::Load { w, dst, addr } => {
                let read = Range {
                    addr,
                    len: word::bytes(w),
                };
                if to.holds(read)
                    && (to.len < VECTOR || s.f.classes[dst.id as usize % REGS] == Class::Int)
                    && same_start(addr, to.addr)
                {
                    return true;
                }
            }
            Inst::Copy { src, len, .. } => {
                let read = Range { addr: src, len };
                if to.len < len && len <= MAX_COPY && read.holds(to) && same_start(src, to.addr) {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

/// How many rows are looked through for the reads of a longer copy.
const MAX_FAR_AHEAD: u32 = 64;

/// Whether rows before any call load more than half of the range's words into integer registers.
fn reads_most(s: &Sight, to: Range, rows: Run) -> bool
    requires { Sees s.now × (rows.first + rows.len ≤ INSTS) }
{
    let mut read: u32 = 0;
    for row in rows.first..rows.first + rows.len.min(MAX_FAR_AHEAD) {
        match s.f.insts[row as usize] {
            Inst::Call { .. } => break,
            Inst::Load { dst, addr, .. } => {
                let past = addr.disp as i64 - to.addr.disp as i64;
                if 0 <= past
                    && past < to.len as i64
                    && s.f.classes[dst.id as usize % REGS] == Class::Int
                    && same_start(addr, to.addr)
                {
                    read |= 1 << (past / 8 % 32);
                }
            }
            _ => {}
        }
    }
    16 * read.count_ones() > to.len
}

/// The first rows of the run, as many as `MAX_AHEAD` allows.
fn ahead(rows: Run) -> Run
    ensures { (result.first ≡ rows.first) × (result.len ≤ rows.len) }
{
    Run {
        first: rows.first,
        len: if rows.len < MAX_AHEAD {
            rows.len
        } else {
            MAX_AHEAD
        },
    }
}

/// Whether the rows `after` a copy to the range, which end block `b`, or the first rows of the next
/// blocks read it. In words, the walk can hand the load what was stored.
fn is_read_soon(s: &Sight, to: Range, b: Label, after: Run) -> bool
    requires { Sees s.now × (b.id < BLOCKS) × (after.first + after.len ≤ INSTS) }
{
    if let Base::Reg { .. } = to.addr.base {
        return false;
    }
    if to.len > MAX_READ_COPY {
        return to.len <= MAX_EAGER && reads_most(s, to, after);
    }
    if reads(s, to, ahead(after)) {
        return true;
    }
    if after.len >= MAX_AHEAD {
        return false;
    }
    match s.f.blocks[b.id as usize].term {
        Term::Jump { to: next } => reads(s, to, ahead(rows_of(s.f, next))),
        Term::Branch { yes, no, .. } => {
            reads(s, to, ahead(rows_of(s.f, yes))) || reads(s, to, ahead(rows_of(s.f, no)))
        }
        Term::Switch { .. } | Term::Return { .. } | Term::Stuck => false,
    }
}

fn copies_from(inst: Inst, from: Addr) -> bool {
    match inst {
        Inst::Copy { src, .. } => same_addr(src, from),
        _ => false,
    }
}

/// Whether the copy in the row is a link of a chain that repeats a value's first bytes: the row
/// before reads what it reads, or the row after does and it reads just below what it writes.
/// `expand` makes a loop of a chain.
fn repeats(f: &Func, rows: Run, row: usize) -> bool
    requires {
        (rows.first ≤ row) × (row < rows.first + rows.len) × (rows.first + rows.len ≤ INSTS)
    }
{
    let Inst::Copy { dst, src, len, .. } = f.insts[row] else {
        return false;
    };
    let first = rows.first as usize;
    if first < row && copies_from(f.insts[row - 1], src) {
        return true;
    }
    same_start(src, dst)
        && src.disp as i64 + len as i64 == dst.disp as i64
        && row + 1 < first + rows.len as usize
        && copies_from(f.insts[row + 1], src)
}

/// How many words of the frame are watched for stores.
const WATCHED: usize = 1024;

/// A copy of at most this many bytes costs little more by words than a wait would.
const MAX_EAGER: u32 = 64;

/// The word of the frame at which the address points, if it is watched.
fn frame_word(addr: Addr) -> Option<usize>
    ensures { IfSome result λ at. at < WATCHED }
{
    let (Base::Area, Index::None) = (addr.base, addr.index) else {
        return None;
    };
    let at = word::unsigned(addr.disp as i64) / 8;
    if at < WATCHED as u64 {
        Some(at as usize)
    } else {
        None
    }
}

/// Marks so many words of the frame from the address on, as far as they are watched.
fn mark_words(stored: &mut [bool; WATCHED], addr: Addr, words: u32) {
    if let Some(first) = frame_word(addr) {
        for at in first..WATCHED.min(first + words as usize) {
            stored[at] = true;
        }
    }
}

/// Marks the words of the frame to which some line stores a word or less, and those whose address
/// is taken: a callee writes its result there.
fn mark_stored(f: &Func, stored: &mut [bool; WATCHED])
    requires { f.now.ninsts ≤ INSTS }
{
    for row in 0..f.ninsts {
        match f.insts[row] {
            Inst::Store { addr, .. } => mark_words(stored, addr, 1),
            Inst::Lea { addr, .. } => mark_words(stored, addr, MAX_EAGER / 8),
            _ => {}
        }
    }
}

/// Whether the copy is short, and begins at a word of the frame that is stored alone. How long ago
/// is often out of sight, past a loop or a call that is seldom made.
fn may_wait(stored: &[bool; WATCHED], src: Addr, len: u32, most: u32) -> bool {
    match frame_word(src) {
        Some(at) => len <= most && stored[at],
        None => false,
    }
}

/// The longest argument that is taken to be just built, word by word.
const MAX_GIVEN: u32 = 32;

/// Whether the first block copies a short value whose address the caller gave.
fn is_given(s: &Sight, b: Label, src: Addr, len: u32) -> bool
    requires { Sees s.now }
{
    let (Base::Reg { reg: given }, Index::None) = (src.base, src.index) else {
        return false;
    };
    b.id == 0 && src.disp == 0 && len <= MAX_GIVEN && matches!(s.def_of(reg(given)), Inst::Nop)
}

/// How many lines after a call its last stores may still be on their way.
const MAX_SINCE: u32 = 8;

/// How many lines before a call may take the address that it is lent.
const MAX_BEFORE: u32 = 24;

/// The same as `MAX_EAGER`, just after a call that was lent the bytes.
const MAX_FRESH: u32 = 128;

/// Whether one of the last rows from `first` up to `end` takes the address.
fn takes_address(f: &Func, first: u32, end: u32, at: Addr) -> bool
    requires { end ≤ INSTS }
{
    for row in end.saturating_sub(MAX_BEFORE).max(first)..end {
        if let Inst::Lea { addr, .. } = f.insts[row as usize]
            && same_addr(addr, at)
        {
            return true;
        }
    }
    false
}

/// The longest copy after the rows that goes by words if it may wait.
fn most_after(f: &Func, rows: Run, src: Addr) -> u32
    requires { rows.first + rows.len ≤ INSTS }
{
    let end = rows.first + rows.len;
    for row in end - rows.len.min(MAX_SINCE)..end {
        if let Inst::Call { .. } = f.insts[row as usize]
            && takes_address(f, rows.first, row, src)
        {
            return MAX_FRESH;
        }
    }
    MAX_EAGER
}

fn mark_block(
    s: &Sight,
    stored: &mut [bool; WATCHED],
    b: Label,
    marks: &mut [Batches; INSTS],
) -> bool
    requires { Sees s.now × (b.id < BLOCKS) }
{
    let insts = rows_of(s.f, b);
    let mut any = false;
    for k in 0..insts.len {
        let row = (insts.first + k) as usize;
        if let Inst::Copy { dst, src, len, .. } = s.f.insts[row] {
            let before = Run {
                first: insts.first,
                len: k,
            };
            let after = Run {
                first: insts.first + k + 1,
                len: insts.len - k - 1,
            };
            let is_link = repeats(s.f, insts, row);
            let goes_whole = len <= MAX_PARTED
                && !is_link
                && (may_wait(stored, src, len, most_after(s.f, before, src))
                    || is_given(s, b, src, len)
                    || copy_waits(s, src, len, b, before)
                    || is_read_soon(s, Range { addr: dst, len }, b, after));
            if goes_whole {
                marks[row] = ALL_BATCHES;
                mark_words(stored, dst, len / 8);
            } else if !is_link {
                marks[row] = waiting_batch(s, src, len, b, before);
            }
            any |= marks[row] != 0;
        }
    }
    any
}

/// Marks the row of each short copy that would wait, or whose bytes a load reads soon after.
/// Returns whether it marked any.
pub fn mark_copies(s: &Sight, marks: &mut [Batches; INSTS]) -> bool
    requires { Sees s.now }
{
    for row in 0..s.f.ninsts {
        marks[row] = 0;
    }
    let mut stored = [false; WATCHED];
    mark_stored(s.f, &mut stored);
    let mut any = false;
    for i in 0..s.analyses.graph.norder {
        any |= mark_block(s, &mut stored, s.analyses.graph.order[i], marks);
    }
    any
}
