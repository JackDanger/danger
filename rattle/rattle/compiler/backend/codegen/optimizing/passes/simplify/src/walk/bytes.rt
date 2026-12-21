// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A sum or an or whose bytes all come from one word, or from adjacent bytes of memory, is that
//! word or one load, with its bytes swapped where they stand in the opposite order.

pub mod fields;
pub mod masks;
pub mod shuffled;

ghost { from Rattle.machine.specs.Sizes use size, width };
ghost { from Rattle.machine.types use Width };
ghost { from Rattle.mid.types use UnOp };
ghost { from Rattle.simplify.specs.Kept use Good };
ghost {
  from Rattle.simplify.specs.Rules.Gathering use
    ApartIn, Arranged, Asked, Before, Copies, Fitted, FromMemory, FromWord, IsZero, JoinedAs,
    LoadedAt, MergedAs, MovedFrom, SameLowByte, ShiftedFrom, SideOf, SourceOf, Standing, StandsFor,
    Whole
};
ghost { from Rattle.simplify.specs.Walk.Storing use GivenFor };
ghost {
  from Rattle.simplify.specs.Walk.Told use
    Aimed, Holding, Live, Readable as Readable_, Valued, WalkOk, out_of, values_of, word_of
};
ghost { from Rattle.simplify.specs.Walk.Trying use InstIn };
ghost { from Rattle.simplify.specs.Walk.Values use InTable };
ghost { from Rattle.walk_rules.specs.Lemmas.Arms.Kit use Un as Un_ };
ghost { from RattleLemmas.Tests use Passes as T };
ghost { from RattleLemmas.Widths use bytes };

use crate::edit::{renamed_addr, renamed_operand};
use crate::walk::state::{Dest, Stage, Walk, in_reg};
use crate::walk::tables::values::{Values, def, resolved};
use crate::walk::{arith, memory};
use ids::Class;
use machine::{Size, Width};
use mid::{Addr, BinOp, Func, Inst, Operand, UnOp};
use mid_func::operand::{imm, reg, same, same_start};
use support::word;

/// Byte `nth` of `word`, counted from the lowest.
#[derive(Clone, Copy)]
struct Byte {
    word: Operand,
    nth: u32,
}

fn len_of(s: Size) -> u32
    ensures { result ≡ bytes (size s) }
{
    word::bytes(word::width_of(s))
}

fn is_zero(v: &Values, word: Operand, nth: u32) -> bool
    requires { InTable word × (nth < 8) }
    ensures { T result → IsZero v.now word nth }
{
    (v.known_of(word).zeros >> (8 * nth)) & 0xff == 0xff
}

/// Whether both fit the size, and no bit may be set in both.
fn are_apart(out: &Func, v: &Values, s: Size, a: Operand, b: Operand) -> bool
    requires { InTable a × InTable b }
    ensures { T result → ApartIn out.now v.now s a b }
{
    let x = v.known_of(a);
    let y = v.known_of(b);
    let mask = word::mask(word::width_of(s));
    x.hi <= mask && y.hi <= mask && !x.zeros & !y.zeros == 0
}

/// The side of an or that gives it byte `nth`, where the other has 0.
fn side(out: &Func, v: &Values, a: Operand, b: Operand, nth: u32) -> Option<Byte>
    requires { Readable_ out.now v.now × Live out.now a × Live out.now b × (nth < 8) }
    ensures { SideOf out.now v.now a b nth result }
{
    if is_zero(v, b, nth) {
        Some(Byte { word: a, nth })
    } else if is_zero(v, a, nth) {
        Some(Byte { word: b, nth })
    } else {
        None
    }
}

/// The byte of its operand that an operation with a number leaves as byte `nth`.
fn moved(op: BinOp, s: Size, bits: u64, nth: u32) -> Option<u32>
    requires { nth < bytes (size s) }
    ensures { MovedFrom op s bits nth result }
{
    let len = len_of(s);
    if op == BinOp::And && (bits >> (8 * nth)) & 0xff == 0xff {
        return Some(nth);
    }
    if bits % 8 != 0 || bits >= 8 * len as u64 {
        return None;
    }
    let by = (bits / 8) as u32;
    match op {
        BinOp::Shl if by <= nth => Some(nth - by),
        BinOp::Shr if nth + by < len => Some(nth + by),
        BinOp::Rol => Some((nth + len - by) % len),
        _ => None,
    }
}

fn shifted(op: BinOp, s: Size, lhs: Operand, rhs: Operand, nth: u32) -> Option<Byte>
    requires { nth < bytes (size s) }
    ensures { ShiftedFrom op s lhs rhs nth result }
{
    let Operand::Imm { bits } = rhs else {
        return None;
    };
    let Some(from) = moved(op, s, bits, nth) else {
        return None;
    };
    Some(Byte {
        word: lhs,
        nth: from,
    })
}

/// The byte that the writer of this one copied.
fn before(out: &Func, v: &Values, byte: Byte) -> Option<Byte>
    requires { Readable_ out.now v.now × Standing out.now byte }
    ensures { Before out.now v.now byte result }
{
    let nth = byte.nth;
    match def(out, v, byte.word) {
        Inst::Zext { from, src, .. } if nth < word::bytes(from) => Some(Byte {
            word: reg(src),
            nth,
        }),
        Inst::Un {
            op: UnOp::SwapBytes,
            s,
            src,
            ..
        } if nth < len_of(s) => Some(Byte {
            word: reg(src),
            nth: len_of(s) - 1 - nth,
        }),
        Inst::Bin {
            op,
            s,
            lhs,
            rhs,
            ..
        } if nth < len_of(s) => {
            if op == BinOp::Or || (op == BinOp::Add && are_apart(out, v, s, lhs, rhs)) {
                side(out, v, lhs, rhs, nth)
            } else {
                shifted(op, s, lhs, resolved(out, v, rhs), nth)
            }
        }
        _ => None,
    }
}

const MAX_DEPTH: u32 = 16;

fn is_swapped(out: &Func, v: &Values, word: Operand) -> bool
    requires { Readable_ out.now v.now × Live out.now word }
{
    match def(out, v, word) {
        Inst::Un { op, .. } => op == UnOp::SwapBytes,
        _ => false,
    }
}

fn origin(out: &Func, v: &Values, byte: Byte) -> Byte
    requires { Readable_ out.now v.now × Standing out.now byte }
    ensures { Copies out.now v.now byte result }
{
    origin_after(out, v, byte, false)
}

/// With `stops`, the way back ends at a word whose bytes were swapped.
fn origin_after(out: &Func, v: &Values, byte: Byte, stops: bool) -> Byte
    requires { Readable_ out.now v.now × Standing out.now byte }
    ensures { Copies out.now v.now byte result }
{
    let mut at = byte;
    for counter in 0..MAX_DEPTH {
        if stops && is_swapped(out, v, at.word) {
            return at;
        }
        let Some(earlier) = before(out, v, at) else {
            return at;
        };
        at = earlier;
    }
    at
}

/// Whether the byte is the one `k` bytes above `first`, or both are 0.
fn stands_for(v: &Values, byte: Byte, first: Byte, k: u32) -> bool
    requires { InTable byte.word × InTable first.word × (byte.nth < 8) × (first.nth < 8) × (k < 8) }
    ensures { T result → StandsFor v.now byte first k }
{
    let nth = first.nth + k;
    if same(byte.word, first.word) & (byte.nth == nth) {
        return true;
    }
    if nth >= 8 {
        return false;
    }
    is_zero(v, byte.word, byte.nth) & is_zero(v, first.word, nth)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Order {
    Same,
    Opposite,
}

/// The two words that are joined, the width that the result fits, and the order that is tried. The
/// source is the word, or the run of memory, whose bytes would make the result.
#[derive(Clone, Copy)]
struct Join {
    a: Operand,
    b: Operand,
    width: Width,
    order: Order,
    /// Whether the source may be a swapped word, whose own bytes come from several.
    stops: bool,
}

impl Join {
    /// The origin of the byte that would stand `k` bytes into the source.
    fn source(self, out: &Func, v: &Values, k: u32) -> Option<Byte>
        requires { Asked out.now v.now self k }
        ensures { SourceOf out.now v.now self k result }
    {
        let nth = match self.order {
            Order::Same => k,
            Order::Opposite => word::bytes(self.width) - 1 - k,
        };
        let Some(byte) = side(out, v, self.a, self.b, nth) else {
            return None;
        };
        Some(origin_after(out, v, byte, self.stops))
    }

    /// The lowest of the bytes of one word that make the result.
    fn in_word(self, out: &Func, v: &Values) -> Option<Byte>
        requires { Asked out.now v.now self 0 }
        ensures { FromWord out.now v.now self result }
    {
        let Some(first) = self.source(out, v, 0) else {
            return None;
        };
        for k in 1..word::bytes(self.width) {
            let Some(byte) = self.source(out, v, k) else {
                return None;
            };
            if !stands_for(v, byte, first, k) {
                return None;
            }
        }
        Some(first)
    }

    /// Whether the byte that would stand `k` bytes into the source was loaded `k` bytes past
    /// `start`, and is still there.
    fn is_loaded(self, w: &Walk, start: Addr, k: u32) -> bool
        requires { WalkOk w.now × Asked (out_of w.now) (values_of w.now) self k }
        ensures { T result → LoadedAt w.now self start k }
    {
        let Some(byte) = self.source(w.out, &w.t.values, k) else {
            return false;
        };
        let Inst::Load { w: width, addr, .. } = def(w.out, &w.t.values, byte.word) else {
            return false;
        };
        byte.nth < word::bytes(width)
            && same_start(addr, start)
            && addr.disp as i64 + byte.nth as i64 == start.disp as i64 + k as i64
            && memory::is_current(
                &w.t.table,
                &w.analyses.dom,
                w.block,
                w.version.nth,
                byte.word,
                width,
                addr,
            )
    }

    /// The address of the bytes of memory that make the result.
    fn in_memory(self, w: &Walk) -> Option<Addr>
        requires { WalkOk w.now × Asked (out_of w.now) (values_of w.now) self 0 }
        ensures { FromMemory w.now self result }
    {
        let Some(first) = self.source(w.out, &w.t.values, 0) else {
            return None;
        };
        let Inst::Load { addr: start, .. } = def(w.out, &w.t.values, first.word) else {
            return None;
        };
        for k in 0..word::bytes(self.width) {
            if !self.is_loaded(w, start, k) {
                return None;
            }
        }
        if memory::is_blocked(w, self.width, start) {
            return None;
        }
        Some(start)
    }

    /// The low bytes of the word, in the order that is tried.
    fn arranged(self, w: &mut Walk, dest: Dest, word: Operand) -> Operand
        requires {
            WalkOk w.old × Aimed (out_of w.old) dest × Live (out_of w.old) word × Whole self
        }
        ensures { Valued w.old w.new dest (Holding word) (word_of (Arranged self word)) result }
    {
        match self.order {
            Order::Same => arith::zext(w, dest, self.width, word),
            Order::Opposite => swap(w, dest, word::size_for(self.width), word),
        }
    }

    fn value(self, w: &mut Walk, dest: Dest) -> Option<Operand>
        requires {
            WalkOk w.old
            × Aimed (out_of w.old) dest
            × Asked (out_of w.old) (values_of w.old) self 0
            × Whole self
            × Fitted (out_of w.old) (values_of w.old) self
        }
        ensures { MergedAs w.old w.new dest self.a self.b result }
    {
        if let Some(first) = self.in_word(w.out, &w.t.values) {
            let by = imm(8 * first.nth as u64);
            let word = if first.nth == 0 {
                first.word
            } else {
                arith::plain(w, Dest::Fresh, BinOp::Shr, Size::S64, first.word, by)
            };
            return Some(self.arranged(w, dest, word));
        }
        let Some(start) = self.in_memory(w) else {
            return None;
        };
        let word = memory::load_at(w, Dest::Fresh, Class::Int, self.width, start);
        Some(self.arranged(w, dest, word))
    }
}

fn swap(w: &mut Walk, dest: Dest, s: Size, word: Operand) -> Operand
    requires { WalkOk w.old × Aimed (out_of w.old) dest × Live (out_of w.old) word }
    ensures { Valued w.old w.new dest (Holding word) (word_of (Un_ s UnOp.SwapBytes word)) result }
{
    let src = in_reg(w, Dest::Fresh, word);
    arith::un(w, dest, UnOp::SwapBytes, s, src)
}

/// The narrowest width of two bytes or more that holds these bits.
fn width_for(bits: u64) -> Width
    ensures { (bits < 256 ^ bytes (width result)) × (2 ≤ bytes (width result)) }
{
    if bits <= 0xffff {
        Width::W16
    } else if bits <= 0xffff_ffff {
        Width::W32
    } else {
        Width::W64
    }
}

/// The value of `a | b`. Two bytes are not swapped, since that takes no fewer lines.
fn or_of(w: &mut Walk, dest: Dest, a: Operand, b: Operand) -> Option<Operand>
    requires {
        WalkOk w.old × Aimed (out_of w.old) dest × Live (out_of w.old) a × Live (out_of w.old) b
    }
    ensures { MergedAs w.old w.new dest a b result }
{
    let width = width_for(!w.t.values.known_of(a).zeros | !w.t.values.known_of(b).zeros);
    let mut join = Join {
        a,
        b,
        width,
        order: Order::Same,
        stops: false,
    };
    if let Some(value) = join.value(w, dest) {
        return Some(value);
    }
    if width == Width::W16 {
        return None;
    }
    join.order = Order::Opposite;
    if let Some(value) = join.value(w, dest) {
        return Some(value);
    }
    join.order = Order::Same;
    join.stops = true;
    join.value(w, dest)
}

/// Longer blocks are not searched for a neighboring store.
const MAX_ROWS: u32 = 512;

/// Whether the line of the source stores, one byte above or below `addr`, the byte of the word that
/// stands one below or above `own`.
fn stores_in_reverse(w: &Walk, inst: Inst, addr: Addr, own: Byte) -> bool
    requires { WalkOk w.now × InstIn w.now.f.now inst }
{
    let Inst::Store {
        w: Width::W8,
        addr: at,
        src,
    } = inst
    else {
        return false;
    };
    let place = renamed_addr(&w.t.values.names, at);
    let past = place.disp as i64 - addr.disp as i64;
    if !same_start(place, addr) || (past != 1 && past != -1) {
        return false;
    }
    let word = renamed_operand(&w.t.values.names, src);
    let other = origin(w.out, &w.t.values, Byte { word, nth: 0 });
    same(other.word, own.word) && other.nth as i64 + past == own.nth as i64
}

fn has_reversed_neighbor(w: &Walk, addr: Addr, own: Byte) -> bool
    requires { WalkOk w.now × Good w.now.f.now }
{
    let insts = w.f.blocks[w.block.id as usize].insts;
    if insts.len > MAX_ROWS {
        return false;
    }
    for k in 0..insts.len {
        let inst = w.f.insts[(insts.first + k) as usize];
        if stores_in_reverse(w, inst, addr, own) {
            return true;
        }
    }
    false
}

/// Whether the lowest bytes of the two words are one byte of one word.
fn share_low_byte(out: &Func, v: &Values, a: Operand, b: Operand) -> bool
    requires { Readable_ out.now v.now × Live out.now a × Live out.now b }
    ensures { T result → SameLowByte out.now v.now a b }
{
    let x = origin(out, v, Byte { word: a, nth: 0 });
    let y = origin(out, v, Byte { word: b, nth: 0 });
    same(x.word, y.word) && x.nth == y.nth
}

/// What a store of one byte takes in place of `src`. Where the block stores a word's bytes in the
/// opposite order, the last walk takes each from the swapped word, so that `stores` merges them.
pub fn to_store(w: &mut Walk, addr: Addr, src: Operand) -> Operand
    requires { WalkOk w.old × Live (out_of w.old) src × Good w.old.f.now }
    ensures { GivenFor w.old w.new Width.W8 src result }
{
    if w.stage != Stage::Last {
        return src;
    }
    let own = origin(w.out, &w.t.values, Byte { word: src, nth: 0 });
    let k = w.t.values.known_of(own.word);
    if k.fits(Width::W16) || k.is_exact() || !has_reversed_neighbor(w, addr, own) {
        return src;
    }
    let s = if k.fits(Width::W32) {
        Size::S32
    } else {
        Size::S64
    };
    if own.nth >= len_of(s) {
        return src;
    }
    let swapped = swap(w, Dest::Fresh, s, own.word);
    let by = imm(8 * (len_of(s) - 1 - own.nth) as u64);
    let moved = arith::bin(w, Dest::Fresh, BinOp::Shr, Size::S64, swapped, by);
    if share_low_byte(w.out, &w.t.values, src, moved) {
        moved
    } else {
        src
    }
}

pub fn joined(w: &mut Walk, dest: Dest, s: Size, a: Operand, b: Operand) -> Option<Operand>
    requires {
        WalkOk w.old × Aimed (out_of w.old) dest × Live (out_of w.old) a × Live (out_of w.old) b
    }
    ensures { JoinedAs w.old w.new dest s a b result }
{
    if are_apart(w.out, &w.t.values, s, a, b) {
        or_of(w, dest, a, b)
    } else {
        None
    }
}
