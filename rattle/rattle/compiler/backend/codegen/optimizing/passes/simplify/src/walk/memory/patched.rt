// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A word of a vector in the frame that narrower stores made or changed. A load of it would wait
//! until they reach memory, so the last walk makes it from the registers that hold its parts.

ghost { from Rattle.ids.types use Class };
ghost { from Rattle.machine.specs.Sizes use width as width_of };
ghost { from Rattle.mid.types use Operand };
ghost { from Rattle.simplify.specs.Rules.Addressing use AddrLive };
ghost { from Rattle.simplify.specs.Variants use a_key_load };
ghost {
  from Rattle.simplify.specs.Walk.Storing use
    Assembled, BesideIs, FoundBeside, InVector, Lasted, OffsetIs, Ordered, PatchLive, PatchRow,
    Placed, Prepared, TwoWords, kept_mask
};
ghost { from Rattle.simplify.specs.Walk.Table use Finds };
ghost { from Rattle.simplify.specs.Walk.Told use Live, WalkOk, dom_of, out_of, table_of };
ghost { from Rattle.simplify.specs.Walk.Told.Sides use SidesLive };
ghost { from RattleLemmas.Widths use bytes };

use crate::walk::lanes::sides::Sides;
use crate::walk::lanes::{Line, moved, numbered, sides};
use crate::walk::memory::address::{Step, offset_addr};
use crate::walk::memory::stores::{row_of, words_below};
use crate::walk::memory::{held_word, is_held, is_load_from, key_of, load_waits, upper_half};
use crate::walk::state::{Dest, Stage, Walk};
use crate::walk::tables::values::class;
use ids::Class;
use machine::Width;
use mid::{Addr, Base, BinOp, Inst, LaneOp, Operand, REGS, Reg, VectorOp};
use mid_func::lanes;
use mid_func::operand::{imm, reg};
use support::word;

const AND: LaneOp = LaneOp::Each { op: BinOp::And };

const OR: LaneOp = LaneOp::Each { op: BinOp::Or };

const SHL: LaneOp = LaneOp::Vector { op: VectorOp::Shl };

/// How many rows below a store a load of its word is looked for.
const MAX_SEEN: usize = 64;

fn in_lanes(w: &Walk, version: u64, width: Width, at: Addr) -> Option<Operand>
    requires { WalkOk w.now }
    ensures {
        Finds
          (dom_of w.now)
          (table_of w.now)
          (a_key_load width at Class.Float version)
          w.now.block result
    }
{
    let key = key_of(version, Class::Float, width, at);
    w.t.table.find(&w.analyses.dom, &key, w.block)
}

/// Whether the lines of a patch can be written here.
fn has_lines(w: &Walk) -> bool
    requires { WalkOk w.now }
{
    let set = &w.t.lanes;
    lanes::has(set, OR, Width::W64)
        && lanes::has(set, AND, Width::W64)
        && lanes::has(set, SHL, Width::W64)
        && lanes::has(set, LaneOp::Pick { low: 0, high: 2 }, Width::W32)
}

fn serves(w: &Walk, at: Addr) -> bool
    requires { WalkOk w.now }
{
    let Base::Area = at.base else {
        return false;
    };
    w.stage == Stage::Last && has_lines(w)
}

/// The word at `at`, if registers hold all its parts and no vector register holds it whole.
pub fn assembled(w: &mut Walk, dst: Reg, at: Addr) -> Option<Operand>
    requires { WalkOk w.old × (dst.id < (out_of w.old).nregs) × AddrLive (out_of w.old) at }
    ensures { Assembled w.old w.new dst at result }
{
    if !serves(w, at) || !load_waits(w, Width::W64, at) {
        return None;
    }
    if let Some(_) = in_lanes(w, w.version.nth, Width::W64, at) {
        return None;
    }
    let dest = Dest::Reg { reg: dst };
    if is_held(w, Width::W64, at) {
        let word = held_word(w, Width::W64, at);
        return Some(reg(moved(w, dest, word)));
    }
    let lhs = in_lanes(w, w.version.nth, Width::W32, at)?;
    let rhs = in_lanes(w, w.version.nth, Width::W32, upper_half(Width::W32, at)?)?;
    let line = Line {
        op: LaneOp::Pick { low: 0, high: 2 },
        w: Width::W32,
        lhs,
        rhs,
    };
    Some(numbered(w, dest, line))
}

fn moved_by(at: Addr, by: u64) -> Option<Addr>
    ensures { OffsetIs at by result }
{
    match offset_addr(at.base, at.index, at.disp, by) {
        Step::To { addr } => Some(addr),
        Step::Done => None,
    }
}

/// Whether the load has a load of a word beside it in the source.
fn has_mate(w: &Walk, dst: Reg) -> bool
    requires { WalkOk w.now }
{
    match row_of(w, dst) {
        Some(own) => words_below(w.f, own) > 0 || words_below(w.f, own + 1) > 0,
        None => false,
    }
}

/// Whether an early walk loads this word anew, because no stored value is known for the word that
/// shares its vector register.
pub fn waits_for_mate(w: &Walk, dst: Reg, at: Addr) -> bool
    requires { WalkOk w.now }
{
    let Base::Area = at.base else {
        return false;
    };
    if w.stage == Stage::Last || !has_lines(w) || !has_mate(w, dst) {
        return false;
    }
    let Some(beside) = word_beside(at) else {
        return false;
    };
    match in_lanes(w, w.version.nth, Width::W64, beside) {
        Some(word) => is_load_from(w, word, beside),
        None => true,
    }
}

/// The part in a vector register.
fn in_vector(w: &mut Walk, part: Operand, held: Reg) -> Operand
    requires { WalkOk w.old × Live (out_of w.old) part × (part ≡ Operand.Reg held) }
    ensures { InVector w.old w.new part result }
{
    if class(w.out, held) == Class::Int {
        reg(moved(w, Dest::Fresh, part))
    } else {
        part
    }
}

/// The stored part at its place in a word that is otherwise 0, in a vector register.
fn placed(w: &mut Walk, part: Operand, by: u64) -> Operand
    requires { WalkOk w.old × Live (out_of w.old) part × (by < 8) }
    ensures { Placed w.old w.new part by result }
{
    match part {
        Operand::Imm { bits } => reg(moved(w, Dest::Fresh, imm(bits << (8 * by)))),
        Operand::Reg { reg: held } => {
            let word = in_vector(w, part, held);
            let whole = Sides {
                own: word,
                mate: word,
            };
            sides::shift(w, VectorOp::Shl, Width::W64, whole, 8 * by as u32).own
        }
    }
}

/// A word of the frame and what holds it after a store: `old` holds it before.
#[derive(Clone, Copy)]
pub struct Row {
    pub at: Addr,
    pub old: Operand,
    pub value: Operand,
}

/// What the store in hand leaves in registers: the word round it, and perhaps the word beside that.
#[derive(Clone, Copy)]
pub struct Patch {
    pub own: Row,
    pub beside: Option<Row>,
}

/// Each word of `words`, cleared by its mask, and then with its part. The lines of the two words
/// stand side by side, so that the two stay in one register.
fn two_words(w: &mut Walk, words: Sides, masks: Sides, parts: Sides) -> Sides
    requires {
        WalkOk w.old × SidesLive w.old words × SidesLive w.old masks × SidesLive w.old parts
    }
    ensures { TwoWords w.old w.new words masks parts result }
{
    let low = Line {
        op: AND,
        w: Width::W64,
        lhs: words.own,
        rhs: masks.own,
    };
    let low = numbered(w, Dest::Fresh, low);
    let high = Line {
        op: AND,
        w: Width::W64,
        lhs: words.mate,
        rhs: masks.mate,
    };
    let high = numbered(w, Dest::Fresh, high);
    let own = Line {
        op: OR,
        w: Width::W64,
        lhs: low,
        rhs: parts.own,
    };
    let own = numbered(w, Dest::Fresh, own);
    let mate = Line {
        op: OR,
        w: Width::W64,
        lhs: high,
        rhs: parts.mate,
    };
    let mate = numbered(w, Dest::Fresh, mate);
    Sides { own, mate }
}

/// The mask that clears the width's bytes from byte `by`.
fn kept_bits(width: Width, by: u64) -> u64
    requires { by + bytes (width_of width) ≤ 8 }
    ensures { result ≡ kept_mask by width }
{
    !(word::mask(width) << (8 * by))
}

/// The low three bits of the displacement.
fn byte_in_word(at: Addr) -> u64
    ensures { result < 8 }
{
    (at.disp & 7) as u64
}

/// Whether the word is the low one of its vector, which takes a vector to start at 0 mod 16.
fn is_low_word(at: Addr) -> bool {
    at.disp & 8 == 0
}

/// The word that shares a vector register with this one.
fn word_beside(at: Addr) -> Option<Addr>
    ensures { BesideIs at result }
{
    let step = if is_low_word(at) { 8 } else { word::neg(8) };
    moved_by(at, step)
}

/// The word beside a word of the frame, and the vector register that holds it.
#[derive(Clone, Copy)]
struct Found {
    at: Addr,
    word: Operand,
}

fn beside_word(w: &Walk, start: Addr) -> Option<Found>
    requires { WalkOk w.now }
    ensures { FoundBeside w.now start result }
{
    let at = word_beside(start)?;
    let word = in_lanes(w, w.version.nth, Width::W64, at)?;
    Some(Found { at, word })
}

/// Whether a load of 64 bits from the area into a vector register is among the first rows of
/// `below`.
fn is_loaded_soon(w: &Walk, below: &[Inst]) -> bool
    requires { WalkOk w.now }
{
    for row in 0..below.len().min(MAX_SEEN) {
        if let Inst::Load {
            w: Width::W64,
            dst,
            addr: Addr {
                base: Base::Area,
                ..
            },
        } = below[row]
        {
            if (dst.id as usize) < REGS && class(w.f, dst) == Class::Float {
                return true;
            }
        }
    }
    false
}

/// The lines that give the word round a store of `part`, which fits the width, if a vector register
/// holds it now. The word beside it goes through the same lines unchanged. `below` has the rows
/// after the store.
pub fn prepared(
    w: &mut Walk,
    width: Width,
    at: Addr,
    part: Operand,
    below: &[Inst],
) -> Option<Patch>
    requires { WalkOk w.old × Live (out_of w.old) part }
    ensures { Prepared w.old w.new width at part result }
{
    if width == Width::W64 || !serves(w, at) || !w.t.values.known_of(part).fits(width) {
        return None;
    }
    let by = byte_in_word(at);
    if by + word::bytes(width) as u64 > 8 {
        return None;
    }
    let start = moved_by(at, word::neg(by))?;
    let old = in_lanes(w, w.version.nth, Width::W64, start)?;
    if !is_loaded_soon(w, below) {
        return None;
    }
    let mate = beside_word(w, start);
    let kept = reg(moved(w, Dest::Fresh, imm(kept_bits(width, by))));
    let new = placed(w, part, by);
    match mate {
        Some(found) => {
            let is_low = is_low_word(start);
            let ones = reg(moved(w, Dest::Fresh, imm(u64::MAX)));
            let none = reg(moved(w, Dest::Fresh, imm(0)));
            let words = ordered(is_low, old, found.word);
            let masks = ordered(is_low, kept, ones);
            let parts = ordered(is_low, new, none);
            let both = two_words(w, words, masks, parts);
            let got = ordered(is_low, both.own, both.mate);
            Some(Patch {
                own: Row {
                    at: start,
                    old,
                    value: got.own,
                },
                beside: Some(Row {
                    at: found.at,
                    old: found.word,
                    value: got.mate,
                }),
            })
        }
        None => {
            let cleared = Line {
                op: AND,
                w: Width::W64,
                lhs: old,
                rhs: kept,
            };
            let cleared = numbered(w, Dest::Fresh, cleared);
            let all = Line {
                op: OR,
                w: Width::W64,
                lhs: cleared,
                rhs: new,
            };
            let all = numbered(w, Dest::Fresh, all);
            Some(Patch {
                own: Row {
                    at: start,
                    old,
                    value: all,
                },
                beside: None,
            })
        }
    }
}

/// Says what the words hold in the version that the store began.
pub fn note(w: &mut Walk, patch: Option<Patch>)
    requires { WalkOk w.old × PatchLive w.old patch }
    ensures { WalkOk w.new × Lasted w.old w.new (PatchRow w.old patch) }
{
    let Some(found) = patch else {
        return;
    };
    w.remember(
        key_of(w.version.nth, Class::Float, Width::W64, found.own.at),
        found.own.value,
    );
    if let Some(beside) = found.beside {
        w.remember(
            key_of(w.version.nth, Class::Float, Width::W64, beside.at),
            beside.value,
        );
    }
}

/// The low word first.
fn ordered(is_low: bool, own: Operand, other: Operand) -> Sides
    ensures { Ordered is_low own other result }
{
    if is_low {
        Sides { own, mate: other }
    } else {
        Sides {
            own: other,
            mate: own,
        }
    }
}
