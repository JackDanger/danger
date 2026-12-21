// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A load of a word that a vector register holds.

ghost { from Rattle.simplify.specs.Rules.Inside use WordTaken };
ghost { from Rattle.simplify.specs.Walk.Told use WalkOk, out_of };

use crate::walk::lanes::moved;
use crate::walk::memory::address::{Step, offset_addr};
use crate::walk::memory::key_of;
use crate::walk::state::{Dest, Walk};
use crate::walk::tables::values::{class, def};
use ids::Class;
use machine::Width;
use mid::{Addr, Inst, Operand, Reg};
use mid_func::operand::reg;
use support::word;

/// The first word of a vector that was just stored, moved to a general register: a load would wait
/// for the store. Only a word that a line on lanes made gains that, and a word with another below
/// it may be the high word of a pair.
pub fn first_word(w: &mut Walk, dst: Reg, width: Width, at: Addr) -> Option<Operand>
    requires { WalkOk w.old × (dst.id < (out_of w.old).nregs) }
    ensures { WordTaken w.old w.new dst width at result }
{
    if class(w.out, dst) != Class::Int || width != Width::W64 {
        return None;
    }
    let own = key_of(w.version.nth, Class::Int, Width::W64, at);
    if let Some(_) = w.t.table.find(&w.analyses.dom, &own, w.block) {
        return None;
    }
    let key = key_of(w.version.nth, Class::Float, Width::W64, at);
    let held = w.t.table.find(&w.analyses.dom, &key, w.block)?;
    if let Step::To { addr } = offset_addr(at.base, at.index, at.disp, word::neg(8)) {
        let below = key_of(w.version.nth, Class::Float, Width::W64, addr);
        if let Some(_) = w.t.table.find(&w.analyses.dom, &below, w.block) {
            return None;
        }
    }
    let Inst::Lanes { .. } = def(w.out, &w.t.values, held) else {
        return None;
    };
    Some(reg(moved(w, Dest::Reg { reg: dst }, held)))
}
