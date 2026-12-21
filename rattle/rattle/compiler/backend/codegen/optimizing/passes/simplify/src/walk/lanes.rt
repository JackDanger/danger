// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Value numbering of lines on lanes, and the rules for them. A line's operand is a number only as
//! a shift's count or as the 0 of the last walk's zip, so operands are not resolved here.

pub mod beside;
pub mod chained;
pub mod choosing;
mod divided;
pub mod floats;
pub mod folded;
pub mod picks;
pub mod places;
pub mod shifting;
pub mod sides;
pub mod units;
pub mod widths;

ghost { from Rattle.ids.types use Class };
ghost { from Rattle.machine.types use Width };
ghost { from Rattle.mid.specs.TheConstants use REGS };
ghost { from Rattle.mid.types use Operand, Reg-Type as Reg, VectorOp };
ghost { from Rattle.simplify.specs.Rules.Packing use Halved };
ghost { from Rattle.simplify.specs.Variants use a_key_lanes };
ghost {
  from Rattle.simplify.specs.Walk.Reading use
    CountIs, Masks, ShiftIs, Shifts, lanes_word, shift_line, shl_mask, shr_mask
};
ghost {
  from Rattle.simplify.specs.Walk.Told use
    Aimed, Both as Both_, HeldIn, Holding, Live, Valued, WalkOk, out_of, values_of
};
ghost { from Rattle.simplify.specs.Walk.Told.Counts use PowersOf };
ghost { from Rattle.simplify.specs.Walk.Told.Sides use LineOf };
ghost { from Rattle.simplify.specs.Walk.Told.Tops use LineIn, MaskIs };
ghost { from Rattle.simplify.specs.Walk.Told.Units use FromLanes, LineKnown, SameWord, TakenBack };
ghost { from Rattle.simplify.specs.Walk.Told.Zips use LineFound, ZeroFound };
ghost { from Rattle.simplify.specs.Walk.Values use InTable, ValuesOk };
ghost { from Rattle.simplify.types use walk-state-Dest as Dest };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::values::known;
use crate::walk::memory::parts;
use crate::walk::state::{Dest, Stage, Walk, held, in_reg};
use crate::walk::tables::value_table::Key;
use crate::walk::tables::values::{Values, class, resolved};
use crate::walk::words::halves;
use choosing::{biased, clamped, extremes, masks, signs, tops};
use floats::relaned::packed;
use floats::{bits, relaned, singles};
use ids::Class;
use machine::{Size, Width};
use mid::{BLOCKS, BinOp, Cond, Func, Inst, LaneOp, Operand, REGS, Reg, VectorOp};
use mid_func::lanes;
use mid_func::operand::{imm, is_imm, reg, same};
use shifting::{counted, fields, rotates, scaled, shifts, slides};
use support::word;
use widths::{dots, long, packs, parted, products};

/// What a line on lanes reads, with the width that it takes lanes of.
#[derive(Clone, Copy)]
pub struct Line {
    pub op: LaneOp,
    pub w: Width,
    pub lhs: Operand,
    pub rhs: Operand,
}

/// The value of the line that writes `dst`.
pub fn value(w: &mut Walk, dst: Reg, line: Line) -> Operand
    requires {
        WalkOk w.old
        × (dst.id < (out_of w.old).nregs)
        × Live (out_of w.old) line.lhs
        × Live (out_of w.old) line.rhs
    }
    ensures { Valued w.old w.new (Dest.Reg dst) (Both_ line.lhs line.rhs) (lanes_word line) result }
{
    if let Some(other) = tops::opposite(w, line) {
        return tops::negated(w, dst, line, other);
    }
    if let Some(by) = shift_of(line.op) {
        if let Some(count) = count_of(&w.t.values, line.w, line.rhs) {
            return shifted(w, dst, line, by, count);
        }
    }
    if let Some(value) = counted::by_one_number(w, dst, line) {
        return value;
    }
    if let Some(value) = counted::of_bytes(w, dst, line) {
        return value;
    }
    if masks::finds_zeros(w, line) {
        return reg(moved(w, Dest::Reg { reg: dst }, imm(0)));
    }
    if let Some(found) = masks::after_shift(w, dst, line) {
        let rhs = reg(moved(w, Dest::Fresh, imm(found.bits)));
        let masked = Line {
            op: found.shift.op,
            w: found.shift.w,
            lhs: found.shift.lhs,
            rhs,
        };
        return numbered(w, Dest::Reg { reg: dst }, masked);
    }
    if let Some(value) = chained::joined(w, dst, line) {
        return value;
    }
    if let Some(value) = divided::divided(w, dst, line) {
        return value;
    }
    if let Some(value) = dots::weighed(w, dst, line) {
        return value;
    }
    if let Some(value) = scaled::scaled(w, dst, line) {
        return value;
    }
    if let Some(value) = fields::moved_once(w, dst, line) {
        return value;
    }
    if let Some(value) = products::of_extended(w, dst, line) {
        return value;
    }
    if let Some(value) = long::by_number(w, dst, line) {
        return value;
    }
    if let Some(value) = packs::of_clamped_bytes(w, dst, line) {
        return value;
    }
    if let Some(value) = picks::after_lower(w, dst, line) {
        return value;
    }
    if let Some(value) = rotates::by_bytes(w, dst, line) {
        return value;
    }
    by_rules(w, dst, line)
}

/// The value that the rules for a line give, where it is not written as something else.
fn by_rules(w: &mut Walk, dst: Reg, line: Line) -> Operand
    requires {
        WalkOk w.old
        × (dst.id < (out_of w.old).nregs)
        × Live (out_of w.old) line.lhs
        × Live (out_of w.old) line.rhs
    }
    ensures { Valued w.old w.new (Dest.Reg dst) (Both_ line.lhs line.rhs) (lanes_word line) result }
{
    if let Some(powers) = shifts::as_powers(w, dst, line) {
        return multiplied(w, dst, line, powers);
    }
    if let Some(word) = folded::known(&w.t.values, line, w.stage) {
        return reg(moved(w, Dest::Reg { reg: dst }, imm(word)));
    }
    if same_mask(w, dst, line) {
        return line.rhs;
    }
    if let Some(mask) = signs::known(&w.t.values, line) {
        return reg(moved(w, Dest::Reg { reg: dst }, imm(mask)));
    }
    if let Some(word) = picks::of_constants(&w.t.values, line) {
        return reg(moved(w, Dest::Reg { reg: dst }, imm(word)));
    }
    if let Some(same) = units::given_back(&w.t.values, line) {
        if holds_like(w.out, dst, same) && mate_goes_too(w, dst) {
            return same;
        }
    }
    if let Some(same) = picks::put_back(w, line) {
        if holds_like(w.out, dst, same) {
            return same;
        }
    }
    if let Some(same) = packs::undone(w, line) {
        if holds_like(w.out, dst, same) {
            return same;
        }
    }
    let k = known_of(&w.t.values, line);
    if k.is_exact() {
        return reg(moved(w, Dest::Reg { reg: dst }, imm(k.lo)));
    }
    if masks::repeats(w, line) && holds_like(w.out, dst, line.lhs) {
        return line.lhs;
    }
    if let Some(other) = biased::rewritten(w, dst, line) {
        return numbered(w, Dest::Reg { reg: dst }, other);
    }
    let anew = beside::goes_with_mate(w, dst, line);
    let better = improved(w, dst, line);
    placed(w, dst, better, anew)
}

/// A line that gives the same word at a lower cost.
fn improved(w: &Walk, dst: Reg, line: Line) -> Line
    requires { WalkOk w.now × Live (out_of w.now) line.lhs × Live (out_of w.now) line.rhs }
    ensures { SameWord w.now line result }
{
    if let Some(other) = picks::from_word(w, line) {
        return other;
    }
    if let Some(other) = tops::of_signs(w, line) {
        return other;
    }
    if let Some(other) = products::paired(w, line) {
        return other;
    }
    if let Some(other) = masks::equal(w, dst, line) {
        return other;
    }
    if let Some(other) = masks::unclamped(w, line) {
        return other;
    }
    if let Some(other) = masks::counted(w, line) {
        return other;
    }
    if let Some(other) = extremes::chosen(w, line) {
        return match clamped::clamped(w, other) {
            Some(better) => better,
            None => other,
        };
    }
    if let Some(other) = clamped::clamped(w, line) {
        return other;
    }
    if let Some(other) = products::narrower(w, line) {
        return other;
    }
    if let Some(other) = packs::absorbed(w, line) {
        return other;
    }
    if let Some(other) = parted::upper(w, line) {
        return other;
    }
    if let Some(other) = parted::joined(w, line) {
        return other;
    }
    if let Some(other) = products::of_halves(w, dst, line) {
        return other;
    }
    if let Some(other) = shifts::by_number(w, line) {
        if beside::counts_alike(w, dst, line) {
            return other;
        }
    }
    if let Some(other) = shifts::past_cleared(w, line) {
        return other;
    }
    if let Some(other) = masks::without(w, line) {
        return other;
    }
    if let Some(other) = masks::of_complement(w, line) {
        return other;
    }
    if let Some(other) = masks::kept_first(w, line) {
        return other;
    }
    if let Some(other) = slides::slid_with_mate(w, dst, line) {
        return other;
    }
    if let Some(other) = slides::of_pick(w, dst, line) {
        return other;
    }
    if let Some(other) = long::of_widened(w, line) {
        return other;
    }
    if let Some(other) = long::of_widened_parts(w, line) {
        return other;
    }
    masks::ordered(w, line)
}

fn placed(w: &mut Walk, dst: Reg, line: Line, anew: bool) -> Operand
    requires {
        WalkOk w.old
        × (dst.id < (out_of w.old).nregs)
        × Live (out_of w.old) line.lhs
        × Live (out_of w.old) line.rhs
    }
    ensures { Valued w.old w.new (Dest.Reg dst) (Both_ line.lhs line.rhs) (lanes_word line) result }
{
    if let Operand::Imm { bits } = line.rhs {
        if holds_number(w, line, bits) {
            let rhs = reg(moved(w, Dest::Fresh, imm(bits)));
            return put(w, dst, Line { rhs, ..line }, anew);
        }
    }
    put(w, dst, line, anew)
}

/// Whether a number that a line of a loop reads goes to a register, so that it can be hoisted.
fn holds_number(w: &Walk, line: Line, bits: u64) -> bool
    requires { WalkOk w.now }
    ensures { bits < 2 ^ 64 }
{
    let is_word = matches!(line.op, LaneOp::Each { .. } | LaneOp::Float { .. });
    is_word
        && bits != 0
        && w.stage == Stage::Last
        && w.analyses.loops.depth[w.block.id as usize] > 0
}

fn put(w: &mut Walk, dst: Reg, line: Line, anew: bool) -> Operand
    requires {
        WalkOk w.old
        × (dst.id < (out_of w.old).nregs)
        × Live (out_of w.old) line.lhs
        × Live (out_of w.old) line.rhs
    }
    ensures { Valued w.old w.new (Dest.Reg dst) (Both_ line.lhs line.rhs) (lanes_word line) result }
{
    if anew {
        return written(w, Dest::Reg { reg: dst }, line);
    }
    numbered(w, Dest::Reg { reg: dst }, line)
}

/// Whether the line on the other word, if there is one, gives an operand back as well.
fn mate_goes_too(w: &Walk, dst: Reg) -> bool
    requires { WalkOk w.now }
{
    let Some(other) = beside::mate(w, dst) else {
        return true;
    };
    match units::given_back(&w.t.values, other) {
        Some(_) => true,
        None => false,
    }
}

/// The class of the register that a line writes.
fn class_of(out: &Func, dest: Dest) -> Class
    requires { Aimed out.now dest × (out.now.nregs ≤ REGS) }
{
    match dest {
        Dest::Reg { reg } => class(out, reg),
        Dest::Fresh => Class::Float,
    }
}

/// The line, or the register that already holds its result.
pub fn numbered(w: &mut Walk, dest: Dest, line: Line) -> Operand
    requires {
        WalkOk w.old
        × Aimed (out_of w.old) dest
        × Live (out_of w.old) line.lhs
        × Live (out_of w.old) line.rhs
    }
    ensures { LineOf w.old w.new dest line result }
{
    let key = key_of(w.out, dest, line);
    if let Some(value) = w.t.table.find(&w.analyses.dom, &key, w.block) {
        return value;
    }
    written(w, dest, line)
}

/// The vector register that already holds the line's result.
pub fn found(w: &Walk, line: Line) -> Option<Operand>
    requires { WalkOk w.now }
    ensures { LineFound w.now line result }
{
    let key = key_of(w.out, Dest::Fresh, line);
    w.t.table.find(&w.analyses.dom, &key, w.block)
}

/// The vector register that already holds 0.
pub fn zero_found(w: &Walk) -> Option<Operand>
    requires { WalkOk w.now }
    ensures { ZeroFound w.now result }
{
    let key = Key::Moved {
        class: Class::Float,
        src: imm(0),
    };
    let Some(Operand::Reg { reg: zero }) = w.t.table.find(&w.analyses.dom, &key, w.block) else {
        return None;
    };
    Some(reg(zero))
}

fn key_of(out: &Func, dest: Dest, line: Line) -> Key
    requires { Aimed out.now dest × (out.now.nregs ≤ REGS) }
    ensures { (c : Class) × (result ≡ a_key_lanes line.op line.w c line.lhs line.rhs) }
{
    Key::Lanes {
        op: line.op,
        w: line.w,
        class: class_of(out, dest),
        lhs: line.lhs,
        rhs: line.rhs,
    }
}

pub fn written(w: &mut Walk, dest: Dest, line: Line) -> Operand
    requires {
        WalkOk w.old
        × Aimed (out_of w.old) dest
        × Live (out_of w.old) line.lhs
        × Live (out_of w.old) line.rhs
    }
    ensures { LineIn w.old w.new dest line result }
{
    let key = key_of(w.out, dest, line);
    let k = known_of(&w.t.values, line);
    let dst = w.target_float(dest);
    let inst = Inst::Lanes {
        op: line.op,
        w: line.w,
        dst,
        lhs: line.lhs,
        rhs: line.rhs,
    };
    let value = w.define(inst, dst, k);
    w.remember(key, value);
    value
}

/// The most that the distances between eight pairs of bytes come to.
const MAX_DISTANCES: u64 = 8 * 255;

/// What is known of the word, for the lines that work on it whole.
fn known_of(v: &Values, line: Line) -> known::Known
    requires { ValuesOk v.now × InTable line.lhs × InTable line.rhs }
    ensures { LineKnown v.now line result }
{
    let a = v.known_of(line.lhs);
    let b = v.known_of(line.rhs);
    let whole = line.w == Width::W64;
    if singles::is_single(v, line) {
        return known::of_width(Width::W32);
    }
    if let Some(few) = tops::known_of(line) {
        return few;
    }
    match line.op {
        LaneOp::Each { op: BinOp::And } => known::bin(BinOp::And, Size::S64, a, b),
        LaneOp::Each { op: BinOp::Add } if whole => known::bin(BinOp::Add, Size::S64, a, b),
        LaneOp::Vector { op } => match op {
            VectorOp::Shr if whole && b.hi < 64 => known::bin(BinOp::Shr, Size::S64, a, b),
            VectorOp::Shl if whole && b.hi < 64 => known::bin(BinOp::Shl, Size::S64, a, b),
            VectorOp::SumAbs => known::range(0, MAX_DISTANCES),
            VectorOp::ZipLow | VectorOp::ZipHigh if line.w == Width::W32 && b.hi == 0 => {
                known::of_width(Width::W32)
            }
            VectorOp::MulWide => {
                let low = known::low(Width::W32, a);
                known::bin(BinOp::Mul, Size::S64, low, known::low(Width::W32, b))
            }
            _ => known::ANY,
        },
        _ => known::ANY,
    }
}

/// The shift by a number that does what the line does with a count in each lane.
pub fn shift_of(op: LaneOp) -> Option<VectorOp>
    ensures { ShiftIs op result }
{
    let LaneOp::Each { op: each } = op else {
        return None;
    };
    match each {
        BinOp::Shl => Some(VectorOp::Shl),
        BinOp::Shr => Some(VectorOp::Shr),
        BinOp::Sar => Some(VectorOp::Sar),
        _ => None,
    }
}

fn multiplied(w: &mut Walk, dst: Reg, line: Line, powers: u64) -> Operand
    requires {
        WalkOk w.old
        × (dst.id < (out_of w.old).nregs)
        × Live (out_of w.old) line.lhs
        × Live (out_of w.old) line.rhs
        × PowersOf (values_of w.old) line (Option.some powers)
    }
    ensures { Valued w.old w.new (Dest.Reg dst) (Both_ line.lhs line.rhs) (lanes_word line) result }
{
    let rhs = reg(moved(w, Dest::Fresh, imm(powers)));
    let op = LaneOp::Each { op: BinOp::Mul };
    numbered(w, Dest::Reg { reg: dst }, Line { op, rhs, ..line })
}

/// The count, modulo the width, of a word that holds one count in each lane.
fn count_of(v: &Values, width: Width, rhs: Operand) -> Option<u64>
    requires { InTable rhs }
    ensures { CountIs v.now width rhs result }
{
    let k = v.known_of(rhs);
    if !k.is_exact() {
        return None;
    }
    let first = word::low(width, k.lo);
    let bits = word::bits(width);
    for i in 0..8 / word::bytes(width) {
        if word::low(width, k.lo >> (i * bits)) != first {
            return None;
        }
    }
    Some(first % bits as u64)
}

/// A shift by one number, where the machine has it at this width. Else bytes shift as lanes of 16
/// bits, and any other shift stays for `expand` to split.
fn shifted(w: &mut Walk, dst: Reg, line: Line, by: VectorOp, count: u64) -> Operand
    requires {
        WalkOk w.old
        × (dst.id < (out_of w.old).nregs)
        × Live (out_of w.old) line.lhs
        × Live (out_of w.old) line.rhs
        × Shifts line by
        × CountIs (values_of w.old) line.w line.rhs (Option.some count)
    }
    ensures { Valued w.old w.new (Dest.Reg dst) (Both_ line.lhs line.rhs) (lanes_word line) result }
{
    let dest = Dest::Reg { reg: dst };
    if count == 0 {
        if by != VectorOp::Sar && holds_like(w.out, dst, line.lhs) {
            return line.lhs;
        }
        return numbered(w, dest, line);
    }
    if lanes::has(&w.t.lanes, LaneOp::Vector { op: by }, line.w) {
        return numbered(w, dest, shift_line(by, line.w, line.lhs, count));
    }
    if line.w == Width::W8 && by != VectorOp::Sar {
        return bytes_shifted(w, dst, line.lhs, by, count);
    }
    numbered(w, dest, line)
}

fn shift_line(by: VectorOp, w: Width, lhs: Operand, count: u64) -> Line
    ensures { result ≡ shift_line by w lhs count }
{
    Line {
        op: LaneOp::Vector { op: by },
        w,
        lhs,
        rhs: imm(count),
    }
}

/// Whether the operand is a register of the class of `dst`.
fn holds_like(out: &Func, dst: Reg, operand: Operand) -> bool
    requires { (dst.id < REGS) × Live out.now operand × (out.now.nregs ≤ REGS) }
    ensures { T result → (x : Reg) × (operand ≡ Operand.Reg x) }
{
    match operand {
        Operand::Reg { reg } => class(out, reg) == class(out, dst),
        Operand::Imm { .. } => false,
    }
}

/// A shift of lanes of 16 bits, and the bits that stayed in their own byte.
fn bytes_shifted(w: &mut Walk, dst: Reg, lhs: Operand, by: VectorOp, count: u64) -> Operand
    requires {
        WalkOk w.old
        × (dst.id < (out_of w.old).nregs)
        × Live (out_of w.old) lhs
        × (count < 8)
        × ((by ≡ VectorOp.Shl) ⊎ (by ≡ VectorOp.Shr))
    }
    ensures {
        Valued w.old w.new
          (Dest.Reg dst)
          (Holding lhs)
          (lanes_word (shift_line by Width.W8 lhs count))
          result
    }
{
    let mask = moved(w, Dest::Fresh, imm(byte_mask(by, count)));
    let masked = Line {
        op: LaneOp::ShiftAnd {
            left: by == VectorOp::Shl,
            count: count as u8,
        },
        w: Width::W16,
        lhs,
        rhs: reg(mask),
    };
    numbered(w, Dest::Reg { reg: dst }, masked)
}

/// The bits of each byte that a shift by `count` leaves. `count` is below 8.
fn byte_mask(by: VectorOp, count: u64) -> u64
    requires { count < 8 }
    ensures {
        (by ≡ VectorOp.Shl → result ≡ shl_mask count)
        × (by ≡ VectorOp.Shr → result ≡ shr_mask count)
    }
{
    let byte = if by == VectorOp::Shl {
        0xff << count & 0xff
    } else {
        0xff >> count
    };
    byte * 0x0101_0101_0101_0101
}

/// The vector register from which a move took the word.
pub fn from_lanes(w: &Walk, word: Operand) -> Option<Operand>
    requires { WalkOk w.now × Live (out_of w.now) word }
    ensures { FromLanes w.now word result }
{
    let Operand::Reg { reg: held } = word else {
        return None;
    };
    let from = picks::before_move(w, held, Class::Int);
    if class(w.out, from) == Class::Int {
        None
    } else {
        Some(reg(from))
    }
}

/// The word in a vector register, with no move from a general one.
fn of_halves(w: &mut Walk, word: Operand) -> Option<Operand>
    requires { WalkOk w.old × Live (out_of w.old) word }
    ensures { Halved w.old w.new word result }
{
    match parts::as_float(w, word) {
        Some(loaded) => Some(loaded),
        None => joined_halves(w, word),
    }
}

/// The word from vector registers, if it is two halves that came from such registers, or one half.
fn joined_halves(w: &mut Walk, word: Operand) -> Option<Operand>
    requires { WalkOk w.old × Live (out_of w.old) word }
    ensures { Halved w.old w.new word result }
{
    if !lanes::has(&w.t.lanes, LaneOp::Pick { low: 0, high: 2 }, Width::W32) {
        return None;
    }
    if let Some(line) = relaned::of_half(w, word) {
        return Some(numbered(w, Dest::Fresh, line));
    }
    let parts = halves::of(w.out, &w.t.values, w.block, word)?;
    let Operand::Reg { reg: low } = from_lanes(w, parts.low)? else {
        return None;
    };
    let Operand::Reg { reg: high } = from_lanes(w, parts.high)? else {
        return None;
    };
    Some(packed::word(w, low, high))
}

/// Whether both halves of the word came from vector registers.
pub fn has_halves_of_lanes(w: &Walk, word: Operand) -> bool
    requires { WalkOk w.now × Live (out_of w.now) word }
{
    match halves::of(w.out, &w.t.values, w.block, word) {
        Some(parts) => from_lanes(w, parts.low).is_some() && from_lanes(w, parts.high).is_some(),
        None => false,
    }
}

/// The same, and it is joined best at its store.
pub fn is_of_lanes(w: &Walk, word: Operand) -> bool
    requires { WalkOk w.now × Live (out_of w.now) word }
{
    has_halves_of_lanes(w, word) && !beside::stores_two_words(w)
}

/// Whether a loop that has ended joined the word from two halves. To read them here would keep them
/// apart in that loop.
fn is_joined_deeper(w: &Walk, word: Reg) -> bool
    requires { WalkOk w.now × Live (out_of w.now) (Operand.Reg word) }
{
    let depth = &w.analyses.loops.depth;
    let home = w.t.values.home[word.id as usize % REGS];
    depth[home.id as usize % BLOCKS] > depth[w.block.id as usize % BLOCKS]
        && halves::of(w.out, &w.t.values, home, reg(word)).is_some()
}

/// The register of the class of `dest` from which a move took the word, for a move back to it.
fn moved_back(w: &Walk, dest: Dest, word: Operand) -> Option<Reg>
    requires { WalkOk w.now × Aimed (out_of w.now) dest × Live (out_of w.now) word }
    ensures { TakenBack w.now word result }
{
    let Operand::Reg { reg: held } = word else {
        return None;
    };
    let to = class_of(w.out, dest);
    let by = if to == Class::Int {
        Class::Float
    } else {
        Class::Int
    };
    let from = picks::before_move(w, held, by);
    if to == Class::Int && is_joined_deeper(w, from) {
        return None;
    }
    if (to == Class::Int || from.id != held.id) && class(w.out, from) == to {
        Some(from)
    } else {
        None
    }
}

/// As `held`, but a number goes in a vector register, so that no turn moves it there.
pub fn held_float(w: &mut Walk, operand: Operand) -> Operand
    requires { WalkOk w.old × Live (out_of w.old) operand }
    ensures { HeldIn w.old w.new Dest.Fresh operand result }
{
    if is_imm(operand) && w.analyses.loops.depth[w.block.id as usize] > 0 {
        return reg(moved(w, Dest::Fresh, operand));
    }
    held(w, operand)
}

/// As `held`, but a number goes in a vector register where `dst` is one.
pub fn held_like(w: &mut Walk, dst: Reg, operand: Operand) -> Operand
    requires { WalkOk w.old × Live (out_of w.old) operand }
    ensures { HeldIn w.old w.new Dest.Fresh operand result }
{
    if w.out.classes[dst.id as usize % REGS] == Class::Float {
        held_float(w, operand)
    } else {
        held(w, operand)
    }
}

/// A register of the class of `dest` that holds the word of `src`, which is of another class.
pub fn moved(w: &mut Walk, dest: Dest, src: Operand) -> Reg
    requires { WalkOk w.old × Aimed (out_of w.old) dest × Live (out_of w.old) src }
    ensures { HeldIn w.old w.new dest src (Operand.Reg result) }
{
    let word = resolved(w.out, &w.t.values, src);
    if let Some(back) = moved_back(w, dest, word) {
        return back;
    }
    let key = Key::Moved {
        class: class_of(w.out, dest),
        src: word,
    };
    if let Some(Operand::Reg { reg: found }) = w.t.table.find(&w.analyses.dom, &key, w.block) {
        return found;
    }
    if w.stage == Stage::Last && class_of(w.out, dest) == Class::Float {
        if let Some(both) = of_halves(w, word) {
            return in_reg(w, dest, both);
        }
    }
    let k = w.t.values.known_of(word);
    let dst = w.target_float(dest);
    w.define(Inst::Move { dst, src: word }, dst, k);
    w.remember(key, reg(dst));
    dst
}

/// Whether the line asks which lanes of a mask are negative: each of them is all ones or 0, so the
/// answer is the mask.
fn same_mask(w: &Walk, dst: Reg, line: Line) -> bool
    requires {
        WalkOk w.now
        × (dst.id < (out_of w.now).nregs)
        × Live (out_of w.now) line.lhs
        × Live (out_of w.now) line.rhs
    }
    ensures { T result → MaskIs w.now line }
{
    if !lanes::same(line.op, LaneOp::Test { cond: Cond::Sgt }) {
        return false;
    }
    let k = w.t.values.known_of(line.lhs);
    if !k.is_exact() || k.lo != 0 || !holds_like(w.out, dst, line.rhs) {
        return false;
    }
    match masks::defined(w, line.rhs) {
        Some(_) => tops::is_mask(w, line.rhs, line.w),
        None => false,
    }
}

pub fn is_test(op: LaneOp, width: Width) -> bool
    ensures { T result → Masks op width }
{
    match op {
        LaneOp::Test { .. } => true,
        LaneOp::FloatTest { .. } => width == Width::W32 || width == Width::W64,
        _ => false,
    }
}
