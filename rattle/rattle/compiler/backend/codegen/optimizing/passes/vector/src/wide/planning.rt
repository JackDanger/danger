// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a wide loop and a copy that holds cells both start from.

ghost { from Rattle.expand_theory.specs.Running use Begun, Tabled };
ghost { from Rattle.lower_build.specs.Emits use Whole };
ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid.specs.TheConstants use BLOCKS };
ghost { from Rattle.vector.specs.Readers use Noted };
ghost { from Rattle.vector.specs.Sizes use TablesSized };
ghost { from Rattle.vector.specs.View use Found };
ghost { from Rattle.vector.specs.Wide use Prepared };

use crate::Tables;
use crate::roles::kept::keep_loads;
use crate::turn::Turn;
use crate::wide::restoring::may_leave;
use crate::wide::{Try, count_of, find_way, known, turns_left};
use ids::Label;
use mid::{Func, Term};
use mid_func::build;

/// Reads the turn's rows, counter and ranges, for a copy that holds cells if `holds` is set. It
/// ends `block` with a jump to a block of tests, or to the old loop where there is nothing to try.
pub fn prepare(
    f: &Func,
    out: &mut Func,
    tables: &mut Tables,
    block: Label,
    t: &Turn,
    holds: bool,
) -> Option<Try>
    requires {
        Found f.now t.now
        × Sized out.old
        × (block.id < BLOCKS)
        × Begun out.old block.id
        × (Whole out.old → Tabled f.now out.old)
        × TablesSized tables.old
        × Noted f.now tables.old
    }
    ensures {
        Sized out.new
        × TablesSized tables.new
        × Noted f.now tables.new
        × Prepared f.now t.now tables.new block holds out.old out.new result
    }
{
    keep_loads(&mut tables.plan.roles, f, t, out, holds);
    tables.plan.roles.fill(f, t, out, holds);
    let mut found = None;
    if tables.plan.roles.ok && may_leave(f, t, tables, holds) {
        found = count_of(f, t, &tables.plan, out);
    }
    let jump = Term::Jump { to: t.head };
    let Some(count) = found else {
        build::end(out, block, jump);
        return None;
    };
    tables.most = known::turns(f, t, block);
    let Some(way) = find_way(&mut tables.plan, f, t, out, count.way) else {
        build::end(out, block, jump);
        return None;
    };
    let all = turns_left(out, count);
    let tests = build::label(out);
    build::end(out, block, Term::Jump { to: tests });
    Some(Try {
        tests,
        count,
        all,
        way,
    })
}
