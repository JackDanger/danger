// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A step of `simplify`: a loop that copies a known, small number of bytes becomes one `Copy`,
//! before unrolling would make a load and a store of each element. One that fills a known number of
//! bytes gets a path of plain stores, and the walk then drops the other paths.

ghost { from Rattle.expand.specs.View use Enters };
ghost { from Rattle.expand_theory.specs.Expanded use Expanded };
ghost { from Rattle.expand_theory.specs.Running use Begun, Filled, LeavesIn, Tabled };
ghost { from Rattle.mid.specs.Graph use end_of, graph };
ghost { from Rattle.mid.specs.Grown use Sized, block_row };
ghost { from Rattle.mid.specs.Shape use Shaped, Within };

use crate::bulk::Means;
use crate::emit::has_room;
use crate::fills::MAX_EXPECTED;
use crate::turns::{Loop, Source};
use crate::{bulk, copy_tables, turns};
use ids::{Label, Run};
use mid::{Addr, Func, Inst, Operand, Reg, Term};
use mid_func::{build, lanes};
use support::word;

/// A copy holds all its bytes in registers before it stores any.
pub const MAX_BYTES: u64 = 64;

/// A shorter fill is unrolled, and its stores are merged.
const MIN_FILL: u32 = 17;

const MIN_TURNS: u64 = 9;

/// Past so many rows a longer fill stays a loop, since only the first runs of stores get vectors.
const SHORT_FILL: u32 = 256;

const MAX_ROWS: usize = 8192;

/// A loop that copies `len` bytes from `from`, where its counter begins at `start`.
#[derive(Clone, Copy)]
struct Known {
    found: Loop,
    from: Addr,
    start: u64,
    len: u32,
}

/// The number that the rows move to the register.
fn moved_to(f: &Func, insts: Run, to: Reg) -> Option<u64>
    requires { Sized f.now × Within insts f.now.ninsts }
{
    for row in insts.first..insts.first + insts.len {
        let inst = f.insts[row as usize];
        if let Inst::Move {
            dst,
            src: Operand::Imm { bits },
        } = inst
        {
            if dst.id == to.id {
                return Some(bits);
            }
        }
    }
    None
}

/// The loop that block `b` jumps to, if it copies a known, short range.
fn entered(f: &Func, b: usize) -> Option<Known>
    requires { Sized f.now × Shaped f.now × (b < f.now.nblocks) }
    ensures { Enters f.now b result }
{
    let Term::Jump { to } = f.blocks[b].term else {
        return None;
    };
    let found = turns::find(f, to)?;
    let (Source::Loaded { from, .. }, Operand::Imm { bits: end }) = (found.source, found.end) else {
        return None;
    };
    let start = moved_to(f, f.blocks[b].insts, found.phi)?;
    if end > MAX_BYTES || start >= end || end - start < 2 {
        return None;
    }
    let len = (end - start) * word::bytes(found.w) as u64;
    if len > MAX_BYTES {
        return None;
    }
    Some(Known {
        found,
        from,
        start,
        len: len as u32,
    })
}

/// How many bytes the loop at `to` fills with one byte from block `b` on, if they are known and
/// few, else 0. So many rows are `written` before it.
fn filled(f: &Func, b: usize, to: Label, written: usize) -> u32
    requires { Sized f.now × Shaped f.now × (b < f.now.nblocks) × (to.id < f.now.nblocks) }
{
    let Some(found) = turns::find(f, to) else {
        return 0;
    };
    let Source::Byte { .. } = found.source else {
        return 0;
    };
    let Operand::Imm { bits: end } = found.end else {
        return 0;
    };
    let Some(start) = moved_to(f, f.blocks[b].insts, found.phi) else {
        return 0;
    };
    if start >= end || end - start < MIN_TURNS || end - start > MAX_EXPECTED as u64 {
        return 0;
    }
    let len = (end - start) as u32 * word::bytes(found.w);
    let most = if written <= MAX_ROWS {
        MAX_EXPECTED
    } else {
        SHORT_FILL
    };
    if MIN_FILL <= len && len <= most {
        len
    } else {
        0
    }
}

fn fills(f: &Func, b: usize) -> bool
    requires { Sized f.now × Shaped f.now × (b < f.now.nblocks) }
{
    match f.blocks[b].term {
        Term::Jump { to } => filled(f, b, to, 0) > 0,
        _ => false,
    }
}

fn has_one(f: &Func) -> bool
    requires { Sized f.now × Shaped f.now }
{
    for b in 0..f.nblocks {
        if let Some(_) = entered(f, b) {
            return true;
        }
        if fills(f, b) {
            return true;
        }
    }
    false
}

pub fn same_end(f: &Func, label: Label, out: &mut Func)
    requires {
        Sized f.now
        × Shaped f.now
        × Sized out.old
        × (label.id < f.now.nblocks)
        × Begun out.old label.id
        × (out.old.full ≡ false → Tabled f.now out.old)
    }
    ensures {
        Sized out.new
        × LeavesIn f.now out.old out.new label.id (end_of f.now (block_row f.now label.id).term)
    }
{
    match f.blocks[label.id as usize].term {
        Term::Switch {
            on,
            cases,
            otherwise,
        } => {
            let cases = build::copy_cases(f, out, cases);
            let end = Term::Switch {
                on,
                cases,
                otherwise,
            };
            build::end(out, label, end);
        }
        term => build::end(out, label, term),
    }
}

/// A fill goes by plain words, so that a walk can read each store.
fn fill_or_end(f: &Func, label: Label, out: &mut Func)
    requires {
        Sized f.now
        × Shaped f.now
        × Sized out.old
        × (label.id < f.now.nblocks)
        × Begun out.old label.id
        × (out.old.full ≡ false → Tabled f.now out.old)
    }
    ensures {
        Sized out.new
        × LeavesIn f.now out.old out.new label.id (end_of f.now (block_row f.now label.id).term)
    }
{
    if let Term::Jump { to } = f.blocks[label.id as usize].term {
        let expected = filled(f, label.id as usize, to, out.ninsts);
        if expected > 0 {
            let set = &lanes::NONE;
            return bulk::jump(f, out, label, label, to, &Means { set, expected });
        }
    }
    same_end(f, label, out);
}

fn block(f: &Func, label: Label, out: &mut Func)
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
        build::push(out, f.insts[row as usize]);
    }
    match entered(f, label.id as usize) {
        Some(k) if has_room(out) => bulk::in_one_line(out, label, k.from, k.start, k.len, &k.found),
        _ => fill_or_end(f, label, out),
    }
}

/// Writes `f` to `out`, unless it has no such loop. Returns whether it did.
pub fn widen(f: &Func, out: &mut Func) -> bool
    requires { Sized f.now × Shaped f.now × Sized out.old }
    ensures { Sized out.new × (result ≡ true → Expanded (graph f.now) (graph out.new)) }
{
    if !has_one(f) {
        return false;
    }
    copy_tables(f, out);
    for b in 0..f.nblocks {
        block(f, Label { id: b as u32 }, out);
    }
    !out.full
}
