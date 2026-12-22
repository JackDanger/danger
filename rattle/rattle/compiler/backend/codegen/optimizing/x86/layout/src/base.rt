// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A second base for a large frame. A byte reaches 128 bytes up from `rsp`, and a longer distance
//! takes three more bytes of code. So `rbp`, which allocation left free, points at the 256 bytes
//! past those that most lines name. It is set where the caller's value is last needed.
//! `check_alloc` runs after this search, and emission uses the base where it finds it set.

ghost { from Rattle.block_order.specs.Shape use row_of };
ghost { from Rattle.wide_low.specs.Edges use edge_count };
ghost { from Rattle.wide_low.specs.Grown use Sized };
ghost { from Rattle.wide_low.specs.TheConstants use BLOCKS, INSTS };
ghost { from Rattle.x64_layout.specs.Base use RunsFit };
ghost { from Rattle.x64_layout.specs.TheConstants use base-WORDS as WORDS };
ghost { from Rattle.x64_layout.specs.View use Shaped };

use crate::frame::{Fitted, Frame};
use crate::{apart, frame, shape};
use block_order::graph;
use ids::{Run, Signatures};
use low_func::regs::Locs;
use low_func::{regs, rows};
use machine::{Reg, Size};
use support::run;
use wide_low::{BLOCKS, INSTS, Loc};
use wide_x64_low::{FIRST_VIRTUAL, Func, Inst, Term};
use x64::{Long, Mem, Op, RBP, RSP, Rm};

/// The fewest bytes below the cells, and the fewest lines, of a function that gets a base.
const FEWEST_BYTES: u64 = 192;

const FEWEST_LINES: usize = 300;

/// At least one line in this many that run has to name the area or call.
const RAREST: u64 = 14;

/// Loops deeper than this count no more.
const DEEPEST: u8 = 6;

/// The words that a byte reaches from `rsp`, and from the base to each side.
const NEAR: usize = 16;

/// Words above these count for nothing.
const WORDS: usize = 2048;

/// How many times liveness may go round. Past that there is no base.
const ROUNDS: u32 = 16;

/// A trap of at most this many lines does without the base.
const SHORT_TRAP: u32 = 5;

/// What a block does first with the caller's `rbp`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum First {
    Nothing,
    Read,
    Written,
}

#[derive(Drop)]
pub struct Scratch {
    /// How many lines name each word of the frame.
    pub uses: [u32; WORDS],
    pub firsts: [First; BLOCKS],
    /// Whether the caller's value is in `rbp` and needed, at each block's start and end.
    pub live_in: [bool; BLOCKS],
    pub live_out: [bool; BLOCKS],
    /// Whether the block starts by setting the base.
    pub sets: [bool; BLOCKS],
    pub locs: Locs,
}

fn in_rm(rm: Rm) -> Option<Mem> {
    match rm {
        Rm::Mem { mem } => Some(mem),
        Rm::Reg { .. } => None,
    }
}

/// The memory operand of the operations that name the frame most.
fn operand(op: Op) -> Option<Mem> {
    match op {
        Op::Mov { src, .. } | Op::Movzx { src, .. } | Op::Alu { src, .. } => in_rm(src),
        Op::AluTo { dst, .. } | Op::AluImm { dst, .. } => in_rm(dst),
        Op::Store { dst, .. }
        | Op::StoreImm { dst, .. }
        | Op::FloatStore { dst, .. }
        | Op::VecStore { dst, .. }
        | Op::Long {
            op: Long::Store { dst, .. },
        } => Some(dst),
        Op::Lea { src, .. }
        | Op::FloatLoad { src, .. }
        | Op::VecLoad { src, .. }
        | Op::Long {
            op: Long::Load { src, .. },
        } => Some(src),
        _ => None,
    }
}

/// The distance from `rsp` of a word of the area that the line names.
fn in_area(inst: Inst) -> Option<u64> {
    let Inst::Op { op } = inst else {
        return None;
    };
    let (base, disp) = match operand(op)? {
        Mem::Base { base, disp } | Mem::Indexed { base, disp, .. } => (base, disp),
        Mem::Scaled { .. } => return None,
    };
    if base.n == RSP.n && disp >= 0 {
        Some(disp as u64)
    } else {
        None
    }
}

fn cell(frame: Frame, loc: Loc) -> Option<u64>
    requires { frame.span ≤ 32 }
{
    match loc {
        Loc::Gpr { reg } if reg.n >= FIRST_VIRTUAL => {
            Some(frame.cells as u64 + 8 * (reg.n - FIRST_VIRTUAL) as u64)
        }
        Loc::Xmm { xmm } if xmm.n >= FIRST_VIRTUAL => {
            let span = frame.span as u64;
            Some(frame.vectors as u64 + span * (xmm.n - FIRST_VIRTUAL) as u64)
        }
        _ => None,
    }
}

fn is_base(loc: Loc) -> bool {
    matches!(loc, Loc::Gpr { reg } if reg.n == RBP.n)
}

/// Only moves name a spared register.
fn reads_base(inst: Inst) -> bool {
    matches!(inst, Inst::Move { src, .. } if is_base(src))
}

fn writes_base(inst: Inst) -> bool {
    matches!(inst, Inst::Move { dst, .. } if is_base(dst))
}

fn successor(f: &Func, b: usize, k: u32) -> usize
    requires { Shaped f.now × (b < f.now.nblocks) × (k < edge_count (row_of f.now b).term) }
    ensures { result < f.now.nblocks }
{
    regs::edge(f, &rows::block(f, b).term, k).id as usize
}

/// Whether each block's rows come after those of the block before it.
fn lie_in_order(f: &Func) -> bool
    requires { Sized f.now }
{
    let mut end: u64 = 0;
    for b in 0..f.nblocks {
        let insts = f.blocks[b].insts;
        if (insts.first as u64) < end {
            return false;
        }
        end = insts.first as u64 + insts.len as u64;
    }
    true
}

impl Scratch {
    fn count(&mut self, distance: Option<u64>, weight: u32) {
        if let Some(distance) = distance {
            if distance / 8 < WORDS as u64 {
                let word = (distance / 8) as usize;
                self.uses[word] = self.uses[word].saturating_add(weight);
            }
        }
    }

    /// Counts the words that the block names, and finds what it does first with `rbp`.
    fn survey(&mut self, f: &Func, frame: Frame, b: usize)
        requires { Shaped f.now × (b < f.now.nblocks) × (frame.span ≤ 32) }
    {
        let block = f.blocks[b];
        let weight = apart::weight(block.depth);
        let mut first = First::Nothing;
        for k in 0..block.insts.len {
            let inst = f.insts[(block.insts.first + k) as usize];
            let [one, other] = apart::may_be_cells(inst);
            self.count(cell(frame, one), weight);
            self.count(cell(frame, other), weight);
            self.count(in_area(inst), weight);
            if first == First::Nothing && reads_base(inst) {
                first = First::Read;
            } else if first == First::Nothing && writes_base(inst) {
                first = First::Written;
            }
        }
        let returns = matches!(block.term, Term::Ret);
        self.firsts[b] = first;
        self.live_out[b] = returns;
        self.live_in[b] = first == First::Read || (first == First::Nothing && returns);
        self.sets[b] = false;
    }

    /// The middle of the most used run of words that `rsp` doesn't reach.
    fn middle(&self, words: usize) -> usize
        ensures { result < WORDS }
    {
        let (mut best, mut most, mut sum) = (2 * NEAR, 0, 0u64);
        for last in NEAR..words.min(WORDS) {
            sum = sum.wrapping_add(self.uses[last] as u64);
            if last >= 3 * NEAR {
                sum = sum.wrapping_sub(self.uses[last - 2 * NEAR] as u64);
                if sum > most {
                    best = last + 1 - NEAR;
                }
            }
            most = most.max(sum);
        }
        best
    }

    /// Whether a block's end now needs the caller's value.
    fn go_back(&mut self, f: &Func, b: usize) -> bool
        requires { Shaped f.now × (b < f.now.nblocks) }
    {
        if self.live_out[b] {
            return false;
        }
        for k in 0..apart::edges_of(f, b) {
            if self.live_in[successor(f, b, k)] {
                self.live_out[b] = true;
                self.live_in[b] |= self.firsts[b] == First::Nothing;
                return true;
            }
        }
        false
    }

    /// False if the rounds ran out.
    fn find_lives(&mut self, f: &Func) -> bool
        requires { Shaped f.now }
    {
        for counter in 0..ROUNDS {
            let mut changed = false;
            for done in 0..f.nblocks {
                changed |= self.go_back(f, f.nblocks - 1 - done);
            }
            if !changed {
                return true;
            }
        }
        false
    }

    /// An edge on which the caller's value dies sets the base at its end, unless that would be in
    /// each turn of a loop.
    fn mark_edges(&mut self, f: &Func, b: usize)
        requires { Shaped f.now × (b < f.now.nblocks) }
    {
        let heat = graph::heat(f.blocks[b].depth);
        for k in 0..apart::edges_of(f, b) {
            let to = successor(f, b, k);
            let next = f.blocks[to];
            let is_short_trap = matches!(next.term, Term::Trap) && next.insts.len <= SHORT_TRAP;
            if !self.live_in[to] && graph::heat(next.depth) <= heat && !is_short_trap {
                self.sets[to] = true;
            }
        }
    }

    /// How many lines are to be added to the block.
    fn added_to(&self, f: &Func, b: usize) -> u32
        requires { Shaped f.now × (b < f.now.nblocks) }
    {
        let insts = f.blocks[b].insts;
        let mut added = self.sets[b] as u32;
        if self.firsts[b] == First::Nothing {
            return added;
        }
        let mut live = self.live_out[b];
        for done in 0..insts.len {
            let inst = f.insts[(insts.first + insts.len - 1 - done) as usize];
            added = added.saturating_add((reads_base(inst) && !live) as u32);
            live = reads_base(inst) || (live && !writes_base(inst));
        }
        added
    }

    /// Moves the block's rows up to end at `end`, with those added. Returns where they start.
    fn move_up(&self, f: &mut Func, b: usize, end: u32, setting: Inst) -> u32
        requires { Sized f.old × (b < BLOCKS) × RunsFit f.old (b + 1) × (end ≤ INSTS) }
        ensures { Sized f.new × RunsFit f.new b × (result ≤ end) }
    {
        let insts = f.blocks[b].insts;
        let (mut first, mut live) = (end, self.live_out[b]);
        for done in 0..insts.len {
            let inst = f.insts[(insts.first + insts.len - 1 - done) as usize];
            if reads_base(inst) && !live {
                first = put_before(f, first, setting);
            }
            live = reads_base(inst) || (live && !writes_base(inst));
            first = put_before(f, first, inst);
        }
        if self.sets[b] {
            first = put_before(f, first, setting);
        }
        let len = end - first;
        f.blocks[b].insts = Run { first, len };
        first
    }
}

fn put_before(f: &mut Func, row: u32, inst: Inst) -> u32
    requires { Sized f.old × (row ≤ INSTS) }
    ensures { Sized f.new × (f.new.blocks ≡ f.old.blocks) × (result ≤ row) }
{
    let before = row.saturating_sub(1);
    f.insts[before as usize] = inst;
    before
}

/// Whether the lines that run, by the depth of their loops, go to the frame often. Loops that
/// don't have more use for the register. A block that traps seldom runs.
pub fn uses_frame(f: &Func) -> bool
    requires { Sized f.now }
{
    let (mut all, mut named) = (0u64, 0u64);
    for b in 0..f.nblocks {
        let block = f.blocks[b];
        if !run::within(block.insts, INSTS) {
            return false;
        }
        if matches!(block.term, Term::Trap) {
            continue;
        }
        let runs = 1u64 << (3 * block.depth.min(DEEPEST));
        for k in 0..block.insts.len {
            let inst = f.insts[(block.insts.first + k) as usize];
            all = all.saturating_add(runs);
            if in_area(inst).is_some() || matches!(inst, Inst::Call { .. }) {
                named = named.saturating_add(runs);
            }
        }
    }
    named.saturating_mul(RAREST) >= all
}

/// The register that allocation has to spare, if the function is long and its frame is likely to
/// outgrow what a byte reaches.
pub fn wanted(selected: &Func) -> Option<Reg> {
    let known = selected.area as u64 + 8 * selected.outgoing as u64;
    if known >= FEWEST_BYTES && selected.ninsts >= FEWEST_LINES {
        Some(RBP)
    } else {
        None
    }
}

/// Adds the lines that set the base, if `wanted` gave one.
pub fn plant(f: &mut Func, sigs: &Signatures, base: Option<Reg>, s: &mut Scratch)
    requires { Sized f.old }
    ensures { Sized f.new }
{
    if base.is_none() {
        return;
    }
    if !shape::fits(f, sigs, &mut s.locs) || !lie_in_order(f) {
        return;
    }
    let incoming = ids_func::stack_words(sigs, sigs.of[f.id.id as usize].params);
    let Fitted::Frame { frame } = frame::fit(f, incoming) else {
        return;
    };
    let words = (frame.top as usize / 8).min(WORDS);
    if words <= NEAR {
        return;
    }

    for word in 0..words {
        s.uses[word] = 0;
    }
    for b in 0..f.nblocks {
        s.survey(f, frame, b);
    }
    if !s.find_lives(f) {
        return;
    }
    for b in 0..f.nblocks {
        if s.live_out[b] {
            s.mark_edges(f, b);
        }
    }

    let mut end = f.ninsts as u32;
    for b in 0..f.nblocks {
        end = end.saturating_add(s.added_to(f, b));
    }
    if end as usize > INSTS {
        return;
    }
    let src = Mem::Base {
        base: RSP,
        disp: 8 * s.middle(words) as i32,
    };
    let op = Op::Lea {
        s: Size::S64,
        dst: RBP,
        src,
    };
    f.ninsts = end as usize;
    let nblocks = f.nblocks;
    for done in 0..nblocks {
        end = s.move_up(f, nblocks - 1 - done, end, Inst::Op { op });
    }
}
