// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A part of a word that memory still holds as it was loaded. Loading the part alone takes the
//! place of a copy and a shift, and the whole word often dies.

ghost { from Rattle.machine.specs.Sizes use width as width_of };
ghost { from Rattle.machine.types use Size };
ghost { from Rattle.mid.types use BinOp, Operand };
ghost { from Rattle.simplify.specs.Rules.Packing use Halved };
ghost { from Rattle.simplify.specs.Rules.Parts use PartTaken, part_of };
ghost { from Rattle.simplify.specs.Walk.Told use Aimed, Live, WalkOk, out_of };
ghost { from Rattle.walk_rules.specs.Lemmas.Arms.Kit use On, Zx };

use crate::walk::memory::address::{Step, offset_addr};
use crate::walk::memory::{has_head_between, is_current, load_at};
use crate::walk::state::{Dest, Stage, Walk};
use crate::walk::tables::values::def;
use ids::Class;
use machine::{Size, Width};
use mid::{BinOp, Inst, Operand, REGS};
use support::word;

/// The bytes of this width that lie `by` above the word's first. It waits for the last walk, since
/// whole words make better lanes and stores. No load goes into a loop that the word came before.
fn of(
    w: &mut Walk,
    dest: Dest,
    class: Class,
    word: Operand,
    width: Width,
    by: u32,
) -> Option<Operand>
    requires { WalkOk w.old × Aimed (out_of w.old) dest × Live (out_of w.old) word × (by < 8) }
    ensures { PartTaken w.old w.new dest word (part_of width by word) result }
{
    if w.stage != Stage::Last {
        return None;
    }
    let Inst::Load { w: wide, addr, dst } = def(w.out, &w.t.values, word) else {
        return None;
    };
    let home = w.t.values.home[dst.id as usize % REGS];
    if by + word::bytes(width) > word::bytes(wide) || has_head_between(w.analyses, home, w.block) {
        return None;
    }
    let (table, dom) = (&w.t.table, &w.analyses.dom);
    if !is_current(table, dom, w.block, w.version.nth, word, wide, addr) {
        return None;
    }
    let Step::To { addr: at } = offset_addr(addr.base, addr.index, addr.disp, by as u64) else {
        return None;
    };
    Some(load_at(w, dest, class, width, at))
}

/// What is left of a word above `count` bits, if one load gives it.
pub fn above(w: &mut Walk, dest: Dest, word: Operand, count: u64) -> Option<Operand>
    requires { WalkOk w.old × Aimed (out_of w.old) dest × Live (out_of w.old) word }
    ensures {
        PartTaken w.old w.new dest word (On Size.S64 BinOp.Shr word (Operand.Imm count)) result
    }
{
    match count {
        32 => of(w, dest, Class::Int, word, Width::W32, 4),
        48 => of(w, dest, Class::Int, word, Width::W16, 6),
        56 => of(w, dest, Class::Int, word, Width::W8, 7),
        _ => None,
    }
}

/// The low bytes of a word, or of one that was shifted down by whole bytes.
pub fn low(w: &mut Walk, dest: Dest, word: Operand, width: Width) -> Option<Operand>
    requires { WalkOk w.old × Aimed (out_of w.old) dest × Live (out_of w.old) word }
    ensures { PartTaken w.old w.new dest word (Zx (width_of width) word) result }
{
    if w.t.values.known_of(word).fits(width) {
        return None;
    }
    match def(w.out, &w.t.values, word) {
        Inst::Bin {
            op: BinOp::Shr,
            s: Size::S64,
            lhs,
            rhs: Operand::Imm { bits },
            ..
        } if bits % 8 == 0 && bits < 64 => of(w, dest, Class::Int, lhs, width, (bits / 8) as u32),
        _ => of(w, dest, Class::Int, word, width, 0),
    }
}

/// A word of four bytes, loaded into a vector register.
pub fn as_float(w: &mut Walk, word: Operand) -> Option<Operand>
    requires { WalkOk w.old × Live (out_of w.old) word }
    ensures { Halved w.old w.new word result }
{
    let Operand::Reg { .. } = word else {
        return None;
    };
    if !w.t.values.known_of(word).fits(Width::W32) {
        return None;
    }
    of(w, Dest::Fresh, Class::Float, word, Width::W32, 0)
}
