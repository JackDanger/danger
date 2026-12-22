// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Loads and stores. Memory gets a new version at each write, and equal loads of one version agree.

pub mod address;
pub mod blocked;
pub mod carrying;
pub mod chosen;
mod copied;
mod general;
mod inside;
mod lane;
mod lengths;
pub mod parts;
mod patched;
mod reach;
pub mod stores;
pub mod twins;

ghost { from Rattle.ids.types use Class };
ghost { from Rattle.machine.specs.Sizes use width as width_of };
ghost { from Rattle.mid.specs.TheConstants use BLOCKS, REGS };
ghost { from Rattle.mid.types use Inst };
ghost { from Rattle.simplify.specs.Rules.Addressing use AddrLive, AddrPremise };
ghost { from Rattle.simplify.specs.Variants use a_inst_load, a_key_load };
ghost { from Rattle.simplify.specs.Walk.Between use CanName, Framed, Onward };
ghost {
  from Rattle.simplify.specs.Walk.Halving use AreHalves, assembling, joining, levels_of_parts
};
ghost {
  from Rattle.simplify.specs.Walk.Storing use
    CopyHas, CopyLike, Forgets, HalfIs, NumberIs, OutKept, ShortHas, ShortLike, StoresAnew, UpperIs
};
ghost { from Rattle.simplify.specs.Walk.Table use Finds, Spans, Tabled };
ghost {
  from Rattle.simplify.specs.Walk.Told use
    Aimed, Live, Targeted, Valued, WalkOk, inst_word, no_reg, out_of
};
ghost { from Rattle.simplify.specs.Walk.Values use InTable, ValuesOk };
ghost { from Rattle.simplify.types use walk-state-Dest as Dest };
ghost { from Rattle.simplify_theory.specs.Uses use All, inputs };
ghost { from Rattle.stack.specs.Machine use lifted };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Widths use bits, bytes };

use crate::analyses::Analyses;
use crate::values::known;
use crate::walk::state::{Dest, Stage, Walk};
use crate::walk::tables::value_table::{Key, Table};
use crate::walk::tables::values;
use crate::walk::tables::values::{Values, class, def};
use crate::walk::{arith, bytes, lanes};
use address::{folded, offset_addr};
use blocked::{Range, waits_now};
use ids::{Class, Label};
use machine::{Size, Width};
use mid::{Addr, BLOCKS, Base, BinOp, Func, Inst, Lengths, MAX_COPY, Operand, REGS, Reg};
use mid_flow::dom::Dom;
use mid_flow::loops::Loops;
use mid_func::build;
use mid_func::operand::{imm, reg, same, same_addr};
use shallow::{Descent, FixedStack, Nested, run};
use stack::Step;
use stores::is_of_other_vector;
use support::word;

/// The block that starts the version, and a number that no other version has.
#[derive(Clone, Copy)]
pub struct Version {
    pub home: ids::Label,
    pub nth: u64,
    /// How many rows the table had when the version began: the rows below it are of earlier
    /// versions.
    pub rows: usize,
}

/// Starts a new version.
pub fn forget(w: &mut Walk)
    requires { WalkOk w.old × CanName w.old 1 }
    ensures {
        WalkOk w.new
        × Framed w.old w.new
        × Onward w.old w.new
        × ((out_of w.new).full ≡ false → Forgets w.old w.new)
        × OutKept (out_of w.old) (out_of w.new)
    }
{
    w.versions += 1;
    w.version = Version {
        home: w.block,
        nth: w.versions,
        rows: w.t.table.len(),
    };
}

fn key_of(version: u64, class: Class, width: Width, addr: Addr) -> Key
    ensures { result ≡ a_key_load width addr class version }
{
    Key::Load {
        w: width,
        addr,
        class,
        version,
    }
}

/// Whether `loaded` holds what this load would give now.
pub fn is_current(
    t: &Table,
    dom: &Dom,
    at: Label,
    version: u64,
    loaded: Operand,
    width: Width,
    addr: Addr,
) -> bool
    requires { Tabled t.now × Spans dom.now t.now × (at.id < BLOCKS) }
    ensures {
        result ≡ true
        → Finds dom.now t.now (a_key_load width addr Class.Int version) at (Option.some loaded)
    }
{
    match t.find(dom, &key_of(version, Class::Int, width, addr), at) {
        Some(value) => same(value, loaded),
        None => false,
    }
}

/// The address is already folded.
pub fn load_at(w: &mut Walk, dest: Dest, class: Class, width: Width, addr: Addr) -> Operand
    requires { WalkOk w.old × Aimed (out_of w.old) dest × AddrLive (out_of w.old) addr }
    ensures {
        Valued w.old w.new dest (AddrPremise addr) (inst_word (a_inst_load width no_reg addr)) result
    }
{
    let key = key_of(w.version.nth, class, width, addr);
    if let Some(value) = w.t.table.find(&w.analyses.dom, &key, w.block) {
        return value;
    }
    load_anew(w, dest, class, width, addr)
}

fn target_of(w: &mut Walk, dest: Dest, class: Class) -> Reg
    requires { WalkOk w.old × Aimed (out_of w.old) dest }
    ensures { WalkOk w.new × Targeted w.old w.new dest result × (result.id < (out_of w.new).nregs) }
{
    if class == Class::Int {
        w.target(dest)
    } else {
        w.target_float(dest)
    }
}

fn load_anew(w: &mut Walk, dest: Dest, class: Class, width: Width, addr: Addr) -> Operand
    requires { WalkOk w.old × Aimed (out_of w.old) dest × AddrLive (out_of w.old) addr }
    ensures {
        Valued w.old w.new dest (AddrPremise addr) (inst_word (a_inst_load width no_reg addr)) result
    }
{
    let key = key_of(w.version.nth, class, width, addr);
    let dst = target_of(w, dest, class);
    w.remember(key, reg(dst));
    w.define(
        Inst::Load {
            w: width,
            dst,
            addr,
        },
        dst,
        known::of_width(width),
    )
}

/// The width of which two make this one.
fn half_of(width: Width) -> Option<Width>
    ensures { HalfIs width result }
{
    match width {
        Width::W8 => None,
        Width::W16 => Some(Width::W8),
        Width::W32 => Some(Width::W16),
        Width::W64 => Some(Width::W32),
    }
}

fn upper_half(half: Width, addr: Addr) -> Option<Addr>
    ensures { UpperIs half addr result }
{
    match offset_addr(addr.base, addr.index, addr.disp, word::bytes(half) as u64) {
        address::Step::To { addr } => Some(addr),
        address::Step::Done => None,
    }
}

/// What a load reads.
#[derive(Clone, Copy)]
pub struct Part {
    width: Width,
    addr: Addr,
}

/// How many widths there are, each half of the next.
const WIDTHS: usize = 4;

/// The lower half and the upper.
fn halves_of(whole: Part) -> Option<(Part, Part)>
    ensures { IfSome result λ it. AreHalves whole it.0 it.1 }
{
    let width = half_of(whole.width)?;
    let addr = upper_half(width, whole.addr)?;
    Some((Part { width, ..whole }, Part { width, addr }))
}

/// A part that waits for what its lower half holds, or has that and waits for the upper.
#[derive(Clone, Copy)]
pub enum Halves<V: Copy> {
    Low { upper: Part },
    High { half: Width, low: V },
}

fn side_by_side(half: Width, low: u64, high: u64) -> u64
    requires {
        (bits (width_of half) ≤ 32)
        × (low < 2 ^ bits (width_of half))
        × (high < 2 ^ bits (width_of half))
    }
    ensures { result ≡ low + high * 2 ^ bits (width_of half) }
{
    low + (high << word::bits(half))
}

/// The steps of `number_at`.
#[derive(Drop)]
pub struct Numbers<'w, 'a>(&'w Walk<'a>);

impl Nested<Part> for Numbers<'_, '_> {
    type Frame = Halves<u64>;

    type Value = Option<u64>;

    ghost contract = { lifted joining };

    ghost levels = { levels_of_parts };

    #[inline]
    fn start(&mut self, part: Part) -> Step<Part, Halves<u64>, Option<u64>> {
        let w = self.0;
        let key = key_of(w.version.nth, Class::Int, part.width, part.addr);
        if let Some(value) = w.t.table.find(&w.analyses.dom, &key, w.block) {
            let k = w.t.values.known_of(value);
            if k.is_exact() {
                return Step::Done(Some(word::low(part.width, k.lo)));
            }
        }
        match halves_of(part) {
            Some((lower, upper)) => Step::Call(lower, Halves::Low { upper }),
            None => Step::Done(None),
        }
    }

    #[inline]
    fn resume(
        &mut self,
        whole: Halves<u64>,
        found: Option<u64>,
    ) -> Step<Part, Halves<u64>, Option<u64>> {
        match (whole, found) {
            (_, None) => Step::Done(None),
            (Halves::Low { upper }, Some(low)) => {
                let half = upper.width;
                Step::Call(upper, Halves::High { half, low })
            }
            (Halves::High { half, low }, Some(high)) => {
                let whole = side_by_side(half, low, high);
                Step::Done(Some(whole))
            }
        }
    }
}

/// The number that a load gives now, if it was stored whole or in halves.
fn number_at(w: &Walk, part: Part) -> Option<u64>
    requires { WalkOk w.now }
    ensures { NumberIs w.now part.width part.addr result }
{
    run(&mut Numbers(w), part, FixedStack::<_, WIDTHS>::new())
}

/// The number that two narrower stores left, or that is known in two halves. A load of it could not
/// take its bytes from the two stores, and would wait until both reach memory.
fn joined_number(w: &Walk, width: Width, addr: Addr) -> Option<u64>
    requires { WalkOk w.now }
    ensures { NumberIs w.now width addr result }
{
    let (lower, upper) = halves_of(Part { width, addr })?;
    let low = number_at(w, lower)?;
    let high = number_at(w, upper)?;
    Some(side_by_side(upper.width, low, high))
}

/// How many rows hold what lies there, whole or in parts, or 0 if no row holds some part.
fn parts_held(w: &Walk, width: Width, addr: Addr) -> u32
    requires { WalkOk w.now }
    ensures { result ≤ bytes (width_of width) }
{
    let mut parts = Descent::<_, WIDTHS>::new(Part { width, addr }, WIDTHS as u32 - 1);
    let mut held = 0;
    while let Some((part, _)) = parts.next() {
        let key = key_of(w.version.nth, Class::Int, part.width, part.addr);
        if let Some(_) = w.t.table.find(&w.analyses.dom, &key, w.block) {
            held += 1;
            continue;
        }
        let Some((lower, upper)) = halves_of(part) else {
            return 0;
        };
        parts.enter_both(lower, upper);
    }
    held
}

/// The most parts that a word is built from, unless they are its eight bytes.
const MAX_PARTS: u32 = 4;

/// Whether registers hold what lies there, in few parts or in all the bytes of a word. Rows of
/// loads count as rows of stores do.
fn is_held(w: &Walk, width: Width, addr: Addr) -> bool
    requires { WalkOk w.now }
{
    let parts = parts_held(w, width, addr);
    parts != 0 && (parts <= MAX_PARTS || parts == 8)
}

fn load_waits(w: &Walk, width: Width, addr: Addr) -> bool
    requires { WalkOk w.now }
{
    let len = word::bytes(width);
    waits_now(w, Range { addr, len })
}

/// Whether the last walk is to keep apart the loads that one load of the word could replace, since
/// it would wait for several stores. An earlier walk leaves the load whole for the steps that look
/// for loops.
pub fn is_blocked(w: &Walk, width: Width, addr: Addr) -> bool
    requires { WalkOk w.now }
{
    w.stage == Stage::Last && load_waits(w, width, addr)
}

/// The steps of `held_word`.
impl Nested<Part> for Walk<'_> {
    type Frame = Halves<Operand>;

    type Value = Operand;

    ghost contract = { lifted assembling };

    ghost levels = { levels_of_parts };

    fn start(&mut self, part: Part) -> Step<Part, Halves<Operand>, Operand> {
        let Part { width, addr } = part;
        let key = key_of(self.version.nth, Class::Int, width, addr);
        if let Some(value) = self.t.table.find(&self.analyses.dom, &key, self.block) {
            return Step::Done(value);
        }
        if is_held(self, width, addr) || load_waits(self, width, addr) {
            if let Some((lower, upper)) = halves_of(part) {
                return Step::Call(lower, Halves::Low { upper });
            }
        }
        Step::Done(load_anew(self, Dest::Fresh, Class::Int, width, addr))
    }

    fn resume(
        &mut self,
        whole: Halves<Operand>,
        word: Operand,
    ) -> Step<Part, Halves<Operand>, Operand> {
        match whole {
            Halves::Low { upper } => {
                let half = upper.width;
                Step::Call(upper, Halves::High { half, low: word })
            }
            Halves::High { half, low } => {
                let by = imm(word::bits(half) as u64);
                let raised = arith::bin(self, Dest::Fresh, BinOp::Shl, Size::S64, word, by);
                Step::Done(arith::bin(self, Dest::Fresh, BinOp::Or, Size::S64, low, raised))
            }
        }
    }
}

/// The word that a load gives, from what registers hold of it or of its halves, and by a new load
/// of any part that they do not hold and that need not wait.
fn held_word(w: &mut Walk, width: Width, addr: Addr) -> Operand
    requires { WalkOk w.old × AddrLive (out_of w.old) addr }
    ensures {
        Valued w.old w.new Dest.Fresh
          (AddrPremise addr)
          (inst_word (a_inst_load width no_reg addr))
          result
    }
{
    run(w, Part { width, addr }, FixedStack::<_, WIDTHS>::new())
}

pub fn load(w: &mut Walk, dst: mid::Reg, width: Width, addr: Addr) -> Operand
    requires { WalkOk w.old × (dst.id < (out_of w.old).nregs) × AddrLive (out_of w.old) addr }
    ensures {
        Valued w.old w.new
          (Dest.Reg dst)
          (AddrPremise addr)
          (inst_word (a_inst_load width dst addr))
          result
    }
{
    let at = folded(w, addr);
    let dst_class = class(w.out, dst);
    if let Some(bits) = joined_number(w, width, at) {
        if dst_class == Class::Int {
            return imm(bits);
        }
        return reg(lanes::moved(w, Dest::Reg { reg: dst }, imm(bits)));
    }
    if let Some(value) = chosen::load(w, dst_class, width, at) {
        return value;
    }
    load_folded(w, dst, width, at)
}

/// The load of an address that is already folded, by the rows and the memory that it reads.
fn load_folded(w: &mut Walk, dst: mid::Reg, width: Width, at: Addr) -> Operand
    requires { WalkOk w.old × (dst.id < (out_of w.old).nregs) × AddrLive (out_of w.old) at }
    ensures {
        Valued w.old w.new
          (Dest.Reg dst)
          (AddrPremise at)
          (inst_word (a_inst_load width no_reg at))
          result
    }
{
    let dst_class = class(w.out, dst);
    if is_held_over_loop(w, dst_class, width, at) {
        return load_anew(w, Dest::Reg { reg: dst }, dst_class, width, at);
    }
    if dst_class == Class::Int
        && (is_updated_by_loop(w, width, at) || copied::is_parted(w, dst, width, at))
    {
        return load_anew(w, Dest::Reg { reg: dst }, dst_class, width, at);
    }
    if dst_class == Class::Int {
        if let Some(around) = inside::find(w, width, at) {
            return inside::take(w, width, at, around);
        }
    }
    if let Base::Area = at.base {
        if dst_class == Class::Int && is_held(w, width, at) {
            return held_word(w, width, at);
        }
    }
    if let Some(word) = lane::first_word(w, dst, width, at) {
        return word;
    }
    if dst_class == Class::Int && is_blocked(w, width, at) {
        return held_word(w, width, at);
    }
    if dst_class == Class::Float && width == Width::W64 {
        if let Some(word) = patched::assembled(w, dst, at) {
            return word;
        }
        return load_word_of_lanes(w, dst, width, at);
    }
    if dst_class == Class::Float && width == Width::W32 {
        return load_single(w, dst, width, at);
    }
    load_at(w, Dest::Reg { reg: dst }, dst_class, width, at)
}

fn is_load_from(w: &Walk, a: Operand, at: Addr) -> bool
    requires { WalkOk w.now × Live (out_of w.now) a }
{
    match def(w.out, &w.t.values, a) {
        Inst::Load { addr, .. } => same_addr(addr, at),
        _ => false,
    }
}

/// In how many loops the block that writes `r` lies.
fn depth_of_home(loops: &Loops, v: &Values, r: mid::Reg) -> u8
    requires { ValuesOk v.now × (r.id < REGS) }
{
    loops.depth[v.home[r.id as usize].id as usize % BLOCKS]
}

/// Whether the block that writes `r` lies in more loops than `block`.
fn is_from_deeper(loops: &Loops, v: &Values, r: mid::Reg, block: Label) -> bool
    requires { ValuesOk v.now × (r.id < REGS) × (block.id < BLOCKS) }
{
    depth_of_home(loops, v, r) > loops.depth[block.id as usize]
}

/// How many blocks up a loop's head is looked for.
const MAX_CLIMB: u32 = 16;

/// Whether `below`, or a block between it and `above` in the dominator tree, is a loop's head.
fn has_head_between(a: &Analyses, above: Label, below: Label) -> bool {
    let mut at = below;
    for counter in 0..MAX_CLIMB {
        let row = at.id as usize % BLOCKS;
        if at.id == above.id {
            return false;
        }
        if a.loops.is_head[row] {
            return true;
        }
        at = a.dom.idom[row];
    }
    false
}

/// Whether the register holds no known number, and was written before a loop that leads here.
fn comes_over(a: &Analyses, v: &Values, held: Reg, here: Label) -> bool {
    let row = held.id as usize % REGS;
    !v.known[row].is_exact() && has_head_between(a, v.home[row], here)
}

/// Whether a word of the frame, or its parts, would be held in registers through a loop. A load
/// costs no more than the spill that may follow.
fn is_held_over_loop(w: &Walk, class: Class, width: Width, at: Addr) -> bool
    requires { WalkOk w.now }
{
    let Base::Area = at.base else {
        return false;
    };
    if !has_head_between(w.analyses, w.version.home, w.block) {
        return false;
    }
    let key = key_of(w.version.nth, class, width, at);
    match w.t.table.find(&w.analyses.dom, &key, w.block) {
        Some(Operand::Reg { reg: found }) => comes_over(w.analyses, &w.t.values, found, w.block),
        Some(Operand::Imm { .. }) => false,
        None => class != Class::Int || !inside::is_packed(w, width, at),
    }
}

/// Whether a loop that has ended left the word by an operation on what lay there. To take the word
/// from its register would keep selection from making one instruction of the update.
fn is_updated_by_loop(w: &Walk, width: Width, at: Addr) -> bool
    requires { WalkOk w.now }
{
    let key = key_of(w.version.nth, Class::Int, width, at);
    let Some(Operand::Reg { reg: found }) = w.t.table.find(&w.analyses.dom, &key, w.block) else {
        return false;
    };
    if !is_from_deeper(&w.analyses.loops, &w.t.values, found, w.block) {
        return false;
    }
    match def(w.out, &w.t.values, reg(found)) {
        Inst::Bin { lhs, rhs, .. } => is_load_from(w, lhs, at) || is_load_from(w, rhs, at),
        _ => false,
    }
}

/// Whether a general register stored a number there, or the bits of a float, as `MaybeUninit` does.
fn holds_float(w: &Walk, width: Width, at: Addr) -> bool
    requires { WalkOk w.now }
{
    let key = key_of(w.version.nth, Class::Int, width, at);
    let Some(held) = w.t.table.find(&w.analyses.dom, &key, w.block) else {
        return false;
    };
    let Operand::Reg { reg: found } = held else {
        return true;
    };
    w.t.values.known[found.id as usize % REGS].is_exact()
        || matches!(def(w.out, &w.t.values, held), Inst::Move { .. })
}

fn load_single(w: &mut Walk, dst: mid::Reg, width: Width, at: Addr) -> Operand
    requires { WalkOk w.old × (dst.id < (out_of w.old).nregs) × AddrLive (out_of w.old) at }
    ensures {
        Valued w.old w.new
          (Dest.Reg dst)
          (AddrPremise at)
          (inst_word (a_inst_load width no_reg at))
          result
    }
{
    let dest = Dest::Reg { reg: dst };
    let key = key_of(w.version.nth, Class::Int, width, at);
    if holds_float(w, width, at) {
        if let Some(word) = w.t.table.find(&w.analyses.dom, &key, w.block) {
            return reg(lanes::moved(w, dest, word));
        }
    }
    load_at(w, dest, Class::Float, width, at)
}

/// Whether a general register has the word from a load, so that no store is waited for.
fn holds_load(w: &Walk, width: Width, at: Addr) -> bool
    requires { WalkOk w.now }
{
    let key = key_of(w.version.nth, Class::Int, width, at);
    match w.t.table.find(&w.analyses.dom, &key, w.block) {
        Some(held) => is_load_from(w, held, at),
        None => false,
    }
}

fn moves_held(w: &Walk, width: Width, at: Addr) -> bool
    requires { WalkOk w.now }
{
    (w.stage == Stage::Last && !holds_load(w, width, at)) || holds_float(w, width, at)
}

/// The last walk moves a word that a general register holds, since a load of it and its neighbor
/// as one vector would wait for two stores. Each walk moves a float.
fn load_word_of_lanes(w: &mut Walk, dst: mid::Reg, width: Width, at: Addr) -> Operand
    requires { WalkOk w.old × (dst.id < (out_of w.old).nregs) × AddrLive (out_of w.old) at }
    ensures {
        Valued w.old w.new
          (Dest.Reg dst)
          (AddrPremise at)
          (inst_word (a_inst_load width no_reg at))
          result
    }
{
    let dest = Dest::Reg { reg: dst };
    let key = key_of(w.version.nth, Class::Int, width, at);
    if moves_held(w, width, at) {
        if let Some(word) = w.t.table.find(&w.analyses.dom, &key, w.block) {
            return reg(lanes::moved(w, dest, word));
        }
    }
    if general::is_wanted(w, dst, width, at) {
        return reg(general::load(w, dst, width, at));
    }
    if is_of_other_vector(w, dst, at) || patched::waits_for_mate(w, dst, at) {
        return load_anew(w, dest, Class::Float, width, at);
    }
    load_at(w, dest, Class::Float, width, at)
}

fn class_of(out: &Func, operand: Operand) -> Class
    requires { InTable operand }
{
    match operand {
        Operand::Reg { reg } => class(out, reg),
        Operand::Imm { .. } => Class::Int,
    }
}

pub fn copy_short(w: &mut Walk, dst: Reg, src: Reg, len: Reg, within: Lengths)
    requires {
        WalkOk w.old
        × All (Live (out_of w.old)) (inputs (Inst.Bulk dst src len within))
        × CanName w.old 1
    }
    ensures {
        WalkOk w.new
        × Framed w.old w.new
        × Onward w.old w.new
        × StoresAnew w.old w.new (ShortHas dst src len) (ShortLike dst src len within)
    }
{
    let word = values::resolved(w.out, &w.t.values, reg(len));
    if let Operand::Imm { bits } = word {
        if bits > 0 && bits <= MAX_COPY as u64 {
            return copy(
                w,
                lengths::at_reg(dst),
                lengths::at_reg(src),
                bits as u32,
                false,
            );
        }
    }
    let narrowed = lengths::narrowed(&w.t.values, len, within);
    let line = Inst::Bulk {
        dst,
        src,
        len,
        within: lengths::raised(&w.t.values, len, narrowed),
    };
    build::push(w.out, line);
    forget(w);
}

pub fn copy(w: &mut Walk, dst: Addr, src: Addr, len: u32, apart: bool)
    requires {
        WalkOk w.old × AddrLive (out_of w.old) dst × AddrLive (out_of w.old) src × CanName w.old 1
    }
    ensures {
        WalkOk w.new
        × Framed w.old w.new
        × Onward w.old w.new
        × StoresAnew w.old w.new (CopyHas dst src) (CopyLike dst src len apart)
    }
{
    let to = folded(w, dst);
    let from = folded(w, src);
    if same_addr(to, from) {
        return;
    }
    build::push(
        w.out,
        Inst::Copy {
            dst: to,
            src: from,
            len,
            apart,
        },
    );
    forget(w);
}
