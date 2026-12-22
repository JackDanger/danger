// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A word that shifts and ors put together from bytes of vector registers, on its way to another,
//! comes from lines that move the bytes there. `traced` checks that each byte is the same.

mod traced;

ghost { from Rattle.simplify.specs.Rules.Flagging use Proposes };
ghost { from Rattle.simplify.specs.Walk.Lookup use Emits };
ghost { from Rattle.mid.types use Operand };
ghost { from Rattle.simplify.specs.Walk.Told use HeldIn, Live, WalkOk, out_of };
ghost { from Rattle.simplify.types use walk-state-Dest as Dest };

use crate::walk::bytes::is_zero;
use crate::walk::lanes::beside::{renamed, row};
use crate::walk::lanes::sides::{Sides, with_mate};
use crate::walk::lanes::{Line, has_halves_of_lanes, moved, numbered};
use crate::walk::memory::stores::row_of;
use crate::walk::state::{Dest, Walk};
use crate::walk::tables::value_table::Key;
use crate::walk::tables::values::{class, def};
use ids::Class;
use machine::{Size, Width};
use mid::{BLOCKS, BinOp, Inst, LaneOp, Operand, REGS, Reg, UnOp, VectorOp};
use mid_func::lanes;
use mid_func::operand::{imm, reg, same};
use traced::{agree, source, taken};

/// The most words from which a pair of words is made.
const WORDS: usize = 4;

/// A place that names no byte of a table.
const NOWHERE: u64 = 0x80;

const OR: LaneOp = LaneOp::Each { op: BinOp::Or };

const LOW: LaneOp = LaneOp::Lookup { high: false };

/// The word that gave byte `nth` to the word in hand, or to its mate.
#[derive(Clone, Copy)]
struct Spot {
    in_mate: bool,
    nth: u32,
}

/// The words that give bytes, in the order of their registers.
#[derive(Clone, Copy)]
struct Words {
    regs: [Reg; WORDS],
    spots: [Spot; WORDS],
    len: usize,
}

/// For each byte, the word among `Words` times 8 and the byte in it, or `NOWHERE` for a 0.
#[derive(Clone, Copy)]
struct Map {
    bytes: [u64; 8],
}

impl Words {
    fn new() -> Words {
        let spot = Spot {
            in_mate: false,
            nth: 0,
        };
        Words {
            regs: [Reg { id: u32::MAX }; WORDS],
            spots: [spot; WORDS],
            len: 0,
        }
    }

    fn place(&self, word: Operand) -> Option<usize> {
        self.regs.iter().position(|it| same(reg(*it), word))
    }

    /// A guess.
    fn share_register(&self) -> bool {
        self.len == 2 && self.regs[0].id.wrapping_add(1) == self.regs[1].id
    }

    /// Returns whether there was room.
    fn add(&mut self, word: Reg, spot: Spot) -> bool {
        if self.place(reg(word)).is_some() {
            return true;
        }
        if self.len >= WORDS {
            return false;
        }
        let (mut held, mut from) = (word, spot);
        for k in 0..WORDS {
            if held.id < self.regs[k].id {
                (held, self.regs[k]) = (self.regs[k], held);
                (from, self.spots[k]) = (self.spots[k], from);
            }
        }
        self.len += 1;
        true
    }

    /// Notes the words of which `word` is made. Returns whether vector registers have them all.
    fn note(&mut self, w: &Walk, word: Operand, in_mate: bool) -> bool
        requires { WalkOk w.now × Live (out_of w.now) word }
    {
        for nth in 0..8 {
            if is_zero(&w.t.values, word, nth) {
                continue;
            }
            let Operand::Reg { reg: from } = source(w, word, nth).word else {
                return false;
            };
            if is_one_float(w, from)
                || !is_whole(w, from)
                || !self.add(from, Spot { in_mate, nth })
            {
                return false;
            }
        }
        true
    }

    fn map(&self, w: &Walk, word: Operand) -> Map
        requires { WalkOk w.now × Live (out_of w.now) word }
    {
        let mut bytes = [NOWHERE; 8];
        for nth in 0..8 {
            let from = source(w, word, nth);
            if !is_zero(&w.t.values, word, nth)
                && let Some(at) = self.place(from.word)
            {
                bytes[nth as usize] = (at as u64 % 4) * 8 + from.nth as u64;
            }
        }
        Map { bytes }
    }
}

/// `lanes::moved` joins two such floats, and the lines that gave them.
fn is_one_float(w: &Walk, from: Reg) -> bool
    requires { WalkOk w.now × Live (out_of w.now) (Operand.Reg from) }
{
    matches!(def(w.out, &w.t.values, reg(from)), Inst::FloatBin { .. })
}

/// Whether a vector register has the word.
fn is_whole(w: &Walk, from: Reg) -> bool
    requires { WalkOk w.now × Live (out_of w.now) (Operand.Reg from) }
{
    let key = Key::Moved {
        class: Class::Float,
        src: reg(from),
    };
    class(w.out, from) == Class::Float || w.t.table.find(&w.analyses.dom, &key, w.block).is_some()
}

impl Map {
    /// Whether the operation on these two words gives the bytes.
    fn is_by(&self, op: LaneOp, width: Width, first: u64, second: u64) -> bool {
        for nth in 0..8 {
            let Some(it) = taken(op, width, nth) else {
                return false;
            };
            let word = if it.second { second } else { first };
            if self.bytes[nth as usize] != word.wrapping_mul(8).wrapping_add(it.nth as u64) {
                return false;
            }
        }
        true
    }

    /// The one line that gives the bytes, with the places of its words.
    fn line(&self, words: &Words) -> Option<(LaneOp, Width, u64, u64)> {
        let (first, last) = (self.bytes[0], self.bytes[7]);
        let in_one = LaneOp::Pick {
            low: (first / 4 % 64) as u8,
            high: (last / 4 % 64) as u8,
        };
        if words.share_register() && self.is_by(in_one, Width::W32, 0, 1) {
            return Some((in_one, Width::W32, 0, 1));
        }
        let (a, b) = (first / 8, last / 8);
        let zip = if first % 8 == 0 {
            VectorOp::ZipLow
        } else {
            VectorOp::ZipHigh
        };
        let (low, high) = ((first % 8 / 4) as u8, (last % 8 / 4) as u8);
        let tries = [
            (LaneOp::Vector { op: zip }, Width::W8),
            (LaneOp::Vector { op: zip }, Width::W16),
            (LaneOp::Vector { op: zip }, Width::W32),
            (
                LaneOp::Slide {
                    skip: (first % 8) as u8,
                },
                Width::W64,
            ),
            (
                LaneOp::Pick {
                    low,
                    high: high + 2,
                },
                Width::W32,
            ),
        ];
        let found = tries.iter().find(|it| self.is_by(it.0, it.1, a, b))?;
        Some((found.0, found.1, a, b))
    }

    /// The places in the table of the words `2 * table` and the next.
    fn places(&self, table: u64) -> u64 {
        let mut all = 0u64;
        for nth in 0..8 {
            let from = self.bytes[nth];
            let place = if from / 16 == table {
                from % 16
            } else {
                NOWHERE
            };
            all |= place.wrapping_shl(8 * nth as u32);
        }
        all
    }
}

/// What the move beside that to `dst` takes to a vector register, and whether it comes later.
fn beside(w: &Walk, dst: Reg) -> Option<(Operand, bool)>
    requires { WalkOk w.now }
{
    let own = row_of(w, dst)? as u64;
    if follows(w, own, 1) && (!follows(w, own, 2) || follows(w, own, 3)) {
        return Some((brings(w, own.wrapping_sub(1))?, false));
    }
    Some((brings(w, own + 1)?, true))
}

/// Whether the row so many above, in the same block, is such a move too.
fn follows(w: &Walk, own: u64, back: u64) -> bool
    requires { WalkOk w.now }
{
    let first = w.f.blocks[w.block.id as usize % BLOCKS].insts.first as u64;
    first.saturating_add(back) <= own && brings(w, own.wrapping_sub(back)).is_some()
}

fn brings(w: &Walk, at: u64) -> Option<Operand>
    requires { WalkOk w.now }
{
    match row(w.f, at) {
        Inst::Move {
            dst,
            src: Operand::Reg { reg: from },
        } if w.f.classes[dst.id as usize % REGS] == Class::Float
            && w.f.classes[from.id as usize % REGS] == Class::Int => { Some(renamed(w, reg(from))) }
        _ => None,
    }
}

/// The vector register of the word at the spot.
fn fetch(w: &mut Walk, word: Operand, mate: Operand, spot: Spot) -> Operand
    requires { WalkOk w.old × Live (out_of w.old) word }
    ensures { Emits w.old w.new [ word ] [ result ] }
{
    if spot.in_mate {
        let pair = with_mate(w, word, mate);
        let from = source(w, pair.mate, spot.nth % 8).word;
        return in_vector(w, from);
    }
    let from = source(w, word, spot.nth % 8).word;
    in_vector(w, from)
}

fn is_in_vector(w: &Walk, a: Operand) -> bool
    requires { WalkOk w.now × Live (out_of w.now) a }
{
    matches!(a, Operand::Reg { reg } if class(w.out, reg) == Class::Float)
}

fn in_vector(w: &mut Walk, from: Operand) -> Operand
    requires { WalkOk w.old × Live (out_of w.old) from }
    ensures { Emits w.old w.new [ from ] [ result ] }
{
    if is_in_vector(w, from) {
        return from;
    }
    reg(moved(w, Dest::Fresh, from))
}

fn emit(w: &mut Walk, op: LaneOp, width: Width, lhs: Operand, rhs: Operand) -> Operand
    requires { WalkOk w.old × Live (out_of w.old) lhs × Live (out_of w.old) rhs }
    ensures { Emits w.old w.new [ lhs, rhs ] [ result ] }
{
    let line = Line {
        op,
        w: width,
        lhs,
        rhs,
    };
    numbered(w, Dest::Fresh, line)
}

fn either(w: &mut Walk, a: Sides, b: Sides) -> Sides
    requires {
        WalkOk w.old
        × Live (out_of w.old) a.own
        × Live (out_of w.old) a.mate
        × Live (out_of w.old) b.own
        × Live (out_of w.old) b.mate
    }
    ensures { Emits w.old w.new [ a.own, a.mate, b.own, b.mate ] [ result.own, result.mate ] }
{
    let own = emit(w, OR, Width::W64, a.own, b.own);
    let mate = emit(w, OR, Width::W64, a.mate, b.mate);
    Sides { own, mate }
}

/// Two look-ups, in opposite halves of a table.
fn crossed(w: &mut Walk, high: bool, table: Sides, at: Sides) -> Sides
    requires {
        WalkOk w.old
        × Live (out_of w.old) table.own
        × Live (out_of w.old) table.mate
        × Live (out_of w.old) at.own
        × Live (out_of w.old) at.mate
    }
    ensures {
        Emits w.old w.new [ table.own, table.mate, at.own, at.mate ] [ result.own, result.mate ]
    }
{
    let own = emit(w, LaneOp::Lookup { high }, Width::W8, table.own, at.own);
    let other = LaneOp::Lookup { high: !high };
    let mate = emit(w, other, Width::W8, table.mate, at.mate);
    Sides { own, mate }
}

fn numbers(w: &mut Walk, first: u64, second: u64) -> Sides
    requires { WalkOk w.old }
    ensures { Emits w.old w.new [] [ result.own, result.mate ] }
{
    let own = in_vector(w, imm(first));
    let mate = in_vector(w, imm(second));
    Sides { own, mate }
}

/// The bytes of the table at both words of places, in the lines that selection joins.
fn looked_up(w: &mut Walk, table: Sides, first: u64, second: u64) -> Sides
    requires { WalkOk w.old × Live (out_of w.old) table.own × Live (out_of w.old) table.mate }
    ensures { Emits w.old w.new [ table.own, table.mate ] [ result.own, result.mate ] }
{
    let at = numbers(w, first, second);
    let straight = crossed(w, false, table, at);
    let (own, mate) = (table.mate, table.own);
    let back = crossed(w, true, Sides { own, mate }, at);
    either(w, straight, back)
}

/// The words and the bytes of a pair, the earlier word's first.
#[derive(Clone, Copy)]
struct Plan {
    words: Words,
    mate: Operand,
    first: Map,
    second: Map,
}

impl Plan {
    fn two(self, w: &mut Walk, word: Operand, a: u64, b: u64) -> Sides
        requires { WalkOk w.old × Live (out_of w.old) word }
        ensures { Emits w.old w.new [ word ] [ result.own, result.mate ] }
    {
        let last = self.words.len.saturating_sub(1);
        let spots = self.words.spots;
        let own = fetch(w, word, self.mate, spots[(a as usize).min(last) % WORDS]);
        let mate = fetch(w, word, self.mate, spots[(b as usize).min(last) % WORDS]);
        Sides { own, mate }
    }

    fn in_table(self, w: &mut Walk, word: Operand, table: u64) -> Sides
        requires { WalkOk w.old × Live (out_of w.old) word × (table < 2) }
        ensures { Emits w.old w.new [ word ] [ result.own, result.mate ] }
    {
        let words = self.two(w, word, 2 * table, 2 * table + 1);
        looked_up(
            w,
            words,
            self.first.places(table),
            self.second.places(table),
        )
    }

    fn in_tables(self, w: &mut Walk, word: Operand) -> Sides
        requires { WalkOk w.old × Live (out_of w.old) word }
        ensures { Emits w.old w.new [ word ] [ result.own, result.mate ] }
    {
        let low = self.in_table(w, word, 0);
        if self.words.len <= 2 {
            return low;
        }
        let high = self.in_table(w, word, 1);
        either(w, low, high)
    }
}

fn by_line(w: &mut Walk, word: Operand, words: Words) -> Option<Operand>
    requires { WalkOk w.old × Live (out_of w.old) word }
    ensures { Proposes w.old w.new word result }
{
    let map = words.map(w, word);
    let (op, width, a, b) = map.line(&words)?;
    if !lanes::has(&w.t.lanes, op, width) {
        return None;
    }
    let plan = Plan {
        words,
        mate: word,
        first: map,
        second: map,
    };
    let both = plan.two(w, word, a, b);
    Some(emit(w, op, width, both.own, both.mate))
}

fn by_tables(w: &mut Walk, dst: Reg, word: Operand, own: Words) -> Option<Operand>
    requires { WalkOk w.old × Live (out_of w.old) word }
    ensures { Proposes w.old w.new word result }
{
    let set = &w.t.lanes;
    if !lanes::has(set, LOW, Width::W8) || !lanes::has(set, OR, Width::W64) {
        return None;
    }
    let (other, is_first) = beside(w, dst)?;
    let mate = with_mate(w, word, other).mate;
    let mut words = own;
    if same(mate, word) || !words.note(w, mate, true) {
        return None;
    }
    let (mine, its) = (words.map(w, word), words.map(w, mate));
    let (first, second) = if is_first { (mine, its) } else { (its, mine) };
    let plan = Plan {
        words,
        mate,
        first,
        second,
    };
    let pair = plan.in_tables(w, word);
    if is_first {
        return Some(pair.own);
    }
    Some(pair.mate)
}

/// Two halves are left to the rule that packs the lines which computed them.
fn is_joined(w: &Walk, word: Operand) -> bool
    requires { WalkOk w.now × Live (out_of w.now) word }
{
    if has_halves_of_lanes(w, word) {
        return false;
    }
    match def(w.out, &w.t.values, word) {
        Inst::Bin { op, s, .. } => op == BinOp::Or && matches!(s, Size::S64),
        Inst::Un { op, s, .. } => op == UnOp::SwapBytes && matches!(s, Size::S64),
        _ => false,
    }
}

fn proposed(w: &mut Walk, dst: Reg, word: Operand) -> Option<Operand>
    requires { WalkOk w.old × Live (out_of w.old) word }
    ensures { Proposes w.old w.new word result }
{
    if !is_joined(w, word) {
        return None;
    }
    let mut words = Words::new();
    if !words.note(w, word, false) {
        return None;
    }
    if words.map(w, word).line(&words).is_some() {
        return by_line(w, word, words);
    }
    by_tables(w, dst, word, words)
}

/// The word in a vector register, or as it stands. `dst` is the register to which it moves.
pub fn of(w: &mut Walk, dst: Reg, word: Operand) -> Operand
    requires { WalkOk w.old × Live (out_of w.old) word }
    ensures { HeldIn w.old w.new Dest.Fresh word result }
{
    let Some(found) = proposed(w, dst, word) else {
        return word;
    };
    if !agree(w, word, found) {
        return word;
    }
    found
}
