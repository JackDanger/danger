// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A step of `simplify`: a short copy becomes a load of each word and then a store of each, so that
//! value numbering can hand on what registers hold of them. The caller says which copies, and
//! which of their batches.

ghost { from Rattle.expand_theory.specs.Expanded use Expanded };
ghost { from Rattle.expand_theory.specs.Lemmas.Blocks use Lined };
ghost {
  from Rattle.expand_theory.specs.Parted use
    AllLoaded, AllStored, LieApart, Parts, Reaches, moved_by, width_for
};
ghost { from Rattle.expand_theory.specs.Running use Begun, Filled, Tabled };
ghost { from Rattle.mid.specs.Graph use graph };
ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid.specs.Shape use Shaped };
ghost { from Rattle.mid.specs.TheConstants use REGS };

use crate::copy_tables;
use crate::emit::has_room;
use crate::known::same_end;
use ids::{Class, Label};
use machine::Width;
use mid::{Addr, Func, INSTS, Inst, Reg};
use mid_func::build;
use mid_func::operand::{reg, same_start};
use support::word;

/// The longest copy that goes by words. Its pieces fit the registers that `has_room` leaves.
pub const MAX_PARTED: u32 = 160;

/// A copy of ranges that do not overlap goes by this many bytes at most, so that fewer registers
/// are live at once.
pub const MAX_BATCH: u32 = 32;

/// The longest copy of which some batches go by words.
pub const MAX_BATCHED: u32 = 256;

/// A bit for each batch that goes by words.
pub type Batches = u8;

pub const ALL_BATCHES: Batches = u8::MAX;

/// The widest load that takes no more than `left` bytes.
fn width_for(left: u32) -> Width
    ensures { result ≡ width_for left }
{
    if left >= 8 {
        Width::W64
    } else if left >= 4 {
        Width::W32
    } else if left >= 2 {
        Width::W16
    } else {
        Width::W8
    }
}

/// Whether a displacement reaches each byte of a short copy.
fn has_reach(addr: Addr) -> bool
    ensures { result ≡ true → Reaches addr 256 }
{
    addr.disp <= i32::MAX - MAX_BATCHED as i32
}

fn past(addr: Addr, bytes: u32) -> Addr
    requires { (bytes ≤ 256) × Reaches addr bytes }
    ensures { result ≡ moved_by addr bytes }
{
    Addr {
        base: addr.base,
        index: addr.index,
        disp: addr.disp + bytes as i32,
    }
}

/// The class of the register for the piece at `done`.
fn class_at(paired: bool, done: u32) -> Class {
    if !paired {
        Class::Int
    } else if done % 16 == 0 {
        Class::Low
    } else {
        Class::High
    }
}

/// Loads the pieces into new registers, which follow one another. With `paired`, each two words
/// are the halves of a vector register.
pub fn load_pieces(out: &mut Func, src: Addr, len: u32, paired: bool)
    requires { Sized out.old × (len ≤ 160) × Reaches src len }
    ensures { Sized out.new × AllLoaded out.old out.new src len }
{
    let mut done = 0;
    while done < len {
        let w = width_for(len - done);
        let dst = build::fresh(out, class_at(paired, done));
        let addr = past(src, done);
        build::push(out, Inst::Load { w, dst, addr });
        done += word::bytes(w);
    }
}

/// Stores the pieces from the registers that begin at `first`.
pub fn store_pieces(out: &mut Func, dst: Addr, len: u32, first: Reg)
    requires { Sized out.old × (len ≤ 160) × Reaches dst len × (first.id ≤ REGS) }
    ensures {
        Sized out.new × (out.new.nregs ≡ out.old.nregs) × AllStored out.old out.new dst len first.id
    }
{
    let mut done = 0;
    let mut held = first;
    while done < len {
        let w = width_for(len - done);
        let addr = past(dst, done);
        let src = reg(held);
        build::push(out, Inst::Store { w, addr, src });
        held.id += 1;
        done += word::bytes(w);
    }
}

fn by_words(out: &mut Func, dst: Addr, src: Addr, len: u32)
    requires { Sized out.old × (len ≤ 160) × Reaches src len × Reaches dst len }
    ensures { Sized out.new × ((apart : Bool) → Parts out.old out.new dst src len apart) }
{
    let first = Reg {
        id: out.nregs as u32,
    };
    load_pieces(out, src, len, false);
    store_pieces(out, dst, len, first);
}

fn batch(out: &mut Func, dst: Addr, src: Addr, len: u32, is_wanted: bool)
    requires { Sized out.old × (len ≤ 160) × Reaches src len × Reaches dst len }
    ensures { Sized out.new × Parts out.old out.new dst src len true }
{
    if is_wanted {
        return by_words(out, dst, src, len);
    }
    let apart = true;
    build::push(
        out,
        Inst::Copy {
            dst,
            src,
            len,
            apart,
        },
    );
}

fn lie_apart(dst: Addr, src: Addr, len: u32) -> bool
    ensures { result ≡ true → LieApart dst src len }
{
    let (to, from) = (dst.disp as i64, src.disp as i64);
    same_start(dst, src) && (to + len as i64 <= from || from + len as i64 <= to)
}

/// Goes in batches. The ranges must not overlap.
fn in_batches(out: &mut Func, dst: Addr, src: Addr, len: u32, mut wanted: Batches)
    requires { Sized out.old × (len ≤ 256) × Reaches src len × Reaches dst len }
    ensures { Sized out.new × Parts out.old out.new dst src len true }
{
    let mut done = 0;
    while done < len {
        let left = len - done;
        let bytes = if left < MAX_BATCH { left } else { MAX_BATCH };
        batch(
            out,
            past(dst, done),
            past(src, done),
            bytes,
            wanted & 1 == 1,
        );
        wanted >>= 1;
        done += bytes;
    }
}

fn line(out: &mut Func, inst: Inst, wanted: Batches)
    requires { Sized out.old }
    ensures {
        Sized out.new
        × ((h : ℕ) → (Begun out.old h → Begun out.new h) × Lined out.old out.new h h inst)
    }
{
    if let Inst::Copy {
        dst,
        src,
        len,
        apart,
    } = inst
    {
        if wanted != 0 && len <= MAX_BATCHED && has_reach(dst) && has_reach(src) && has_room(out) {
            if apart {
                return in_batches(out, dst, src, len, wanted);
            }
            if wanted == ALL_BATCHES && len <= MAX_PARTED {
                return by_words(out, dst, src, len);
            }
            if lie_apart(dst, src, len) {
                return in_batches(out, dst, src, len, wanted);
            }
        }
    }
    build::push(out, inst);
}

fn block(f: &Func, label: Label, out: &mut Func, wanted: &[Batches; INSTS])
    requires {
        Sized f.now
        × Shaped f.now
        × Sized out.old
        × (label.id < f.now.nblocks)
        × (out.old.full ≡ false → Tabled f.now out.old)
    }
    ensures { Sized out.new × Filled f.now out.old out.new label.id }
{
    let insts = f.blocks[label.id as usize].insts;
    build::start(out, label);
    for row in insts.first..insts.first + insts.len {
        line(out, f.insts[row as usize], wanted[row as usize]);
    }
    same_end(f, label, out);
}

/// Writes `f` to `out`, with the copies in the wanted rows parted. Returns whether `out` is whole.
/// A copy that finds no registers stays as it is.
pub fn part(f: &Func, out: &mut Func, wanted: &[Batches; INSTS]) -> bool
    requires { Sized f.now × Shaped f.now × Sized out.old }
    ensures { Sized out.new × (result ≡ true → Expanded (graph f.now) (graph out.new)) }
{
    copy_tables(f, out);
    for b in 0..f.nblocks {
        block(f, Label { id: b as u32 }, out, wanted);
    }
    !out.full
}
