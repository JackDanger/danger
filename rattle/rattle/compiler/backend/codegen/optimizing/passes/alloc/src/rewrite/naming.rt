// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The places that an instruction's operands get, as new names.

ghost { from Rattle.low_func.specs.Named use Names4 };
ghost { from Rattle.register_alloc.specs.Ranges use Ranged };

use crate::names::Names;
use crate::operands::Operands;
use crate::vregs::{Kind, VRegs};
use low_func::regs::Locs;
use low_func::rename;
use low_func::rename::MAX_NAMES;
use wide_low::Loc;

pub fn add_all(
    vs: &VRegs,
    os: &Operands,
    places: &[Loc; MAX_NAMES],
    locs: &Locs,
    r: &mut rename::Renaming,
)
    requires { Ranged vs.now × (os.now.len ≤ 4) × (locs.now.len ≤ 272) × Names4 r.old }
    ensures { Names4 r.new }
{
    for k in 0..locs.len {
        let loc = locs.locs[k];
        if let Kind::Virtual { vreg } = vs.bundle_of(loc) {
            let at = os.row_of(vreg);
            if at < MAX_NAMES {
                r.add(loc, places[at]);
            }
        }
    }
}

/// The new names of the function's nth instruction.
pub fn of_inst(
    vs: &VRegs,
    os: &Operands,
    places: &[Loc; MAX_NAMES],
    names: &Names,
    nth: u32,
) -> rename::Renaming
    requires { Ranged vs.now × (os.now.len ≤ 4) }
    ensures { Names4 result }
{
    let mut r = rename::Renaming::new();
    let span = names.span(nth);
    for k in 0..span.all() {
        let vreg = names.at(span, k);
        if vreg.id < vs.count {
            let at = os.row_of(vs.bundle(vreg));
            if at < MAX_NAMES {
                r.add(vs.loc_of(vreg), places[at]);
            }
        }
    }
    r
}
