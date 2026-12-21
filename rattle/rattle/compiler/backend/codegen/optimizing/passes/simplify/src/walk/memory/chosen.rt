// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A load from one of two places that a select picks, where registers hold what both places hold,
//! as in `max` by reference. The same select picks the value, and need not wait for a load.

ghost { from Rattle.simplify.specs.Rules.Addressing use AddrLive };
ghost { from Rattle.simplify.specs.Walk.Storing use LoadsChosen, PicksPlace, PlaceWith, TargetOf };
ghost { from Rattle.simplify.specs.Walk.Told use Live, Readable as Readable_, WalkOk, out_of };

use crate::walk::memory::address::folded;
use crate::walk::memory::key_of;
use crate::walk::state::{Dest, Walk, in_reg};
use crate::walk::tables::values::{Values, def};
use ids::Class;
use machine::Width;
use mid::{Addr, Base, Func, Index, Inst, Operand, Reg, Test};
use mid_func::operand::{is_imm, reg};

/// The select that writes the index of an address, or its base where it has none.
#[derive(Clone, Copy)]
pub struct Choice {
    pub test: Test,
    pub yes: Operand,
    pub no: Operand,
}

fn choice_of(out: &Func, v: &Values, at: Addr) -> Option<Choice>
    requires { Readable_ out.now v.now × AddrLive out.now at }
    ensures { PicksPlace out.now v.now at result }
{
    let picked = match (at.index, at.base) {
        (Index::Scaled { reg: index, .. }, _) => index,
        (Index::None, Base::Reg { reg: base }) => base,
        (Index::None, Base::Area) => return None,
    };
    match def(out, v, reg(picked)) {
        Inst::Select { test, yes, no, .. } => Some(Choice { test, yes, no }),
        _ => None,
    }
}

/// The address with `side` in the place of what the select wrote, folded as a load's is.
fn place_with(w: &mut Walk, at: Addr, side: Operand) -> Addr
    requires { WalkOk w.old × AddrLive (out_of w.old) at × Live (out_of w.old) side }
    ensures { PlaceWith w.old w.new at side result }
{
    let held = in_reg(w, Dest::Fresh, side);
    let place = match at.index {
        Index::Scaled { scale, .. } => Addr {
            index: Index::Scaled { reg: held, scale },
            ..at
        },
        Index::None => Addr {
            base: Base::Reg { reg: held },
            ..at
        },
    };
    folded(w, place)
}

/// The register of the select, if the class has selects of these sides.
fn target_for(w: &mut Walk, class: Class, yes: Operand, no: Operand) -> Option<Reg>
    requires { WalkOk w.old }
    ensures { TargetOf w.old w.new result }
{
    match class {
        Class::Int => Some(w.target(Dest::Fresh)),
        Class::Float if !is_imm(yes) && !is_imm(no) => Some(w.target_float(Dest::Fresh)),
        Class::Float | Class::Low | Class::High => None,
    }
}

/// What the load gives, if it is of that form. The address is already folded.
pub fn load(w: &mut Walk, class: Class, width: Width, at: Addr) -> Option<Operand>
    requires { WalkOk w.old × AddrLive (out_of w.old) at }
    ensures { LoadsChosen w.old w.new width at result }
{
    let own = key_of(w.version.nth, class, width, at);
    if w.t.table.find(&w.analyses.dom, &own, w.block).is_some() {
        return None;
    }
    let choice = choice_of(w.out, &w.t.values, at)?;
    let one = place_with(w, at, choice.yes);
    let other = place_with(w, at, choice.no);
    let first = key_of(w.version.nth, class, width, one);
    let second = key_of(w.version.nth, class, width, other);
    let yes = w.t.table.find(&w.analyses.dom, &first, w.block)?;
    let no = w.t.table.find(&w.analyses.dom, &second, w.block)?;
    let dst = target_for(w, class, yes, no)?;
    let test = choice.test;
    let k = w.t.values.known_of(yes).join(w.t.values.known_of(no));
    let value = w.define(Inst::Select { test, dst, yes, no }, dst, k);
    w.remember(own, value);
    Some(value)
}
