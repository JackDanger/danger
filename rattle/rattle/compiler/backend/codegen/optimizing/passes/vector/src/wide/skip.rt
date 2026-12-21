// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A loop that only counts, as `nth` and `truncate` do, is passed over: its counters get what the
//! last turn leaves in them.

ghost { from Rattle.lower_build.specs.Emits use Whole };
ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.vector.specs.Wide use Plain, Tried, Under };

use crate::Tables;
use crate::ranges::require;
use crate::roles::SUMS;
use crate::turn::Turn;
use crate::wide::Try;
use crate::wide::restoring::{Final, restore};
use crate::wide::guards::{require_count, require_starts};
use expand::emit::test;
use mid::{Cond, Func, Term};
use mid_func::build;
use mid_func::operand::imm;

/// Writes the block that sets the counters, and fills the block of tests. Returns whether that
/// leads past the loop.
pub fn write(f: &Func, out: &mut Func, tables: &Tables, t: &Turn, y: Try) -> bool
    requires {
        Sized out.old
        × Plain f.now t.now tables.now y
        × (tables.now.plan.roles.nsums ≡ 0)
        × (tables.now.plan.ranges.len ≡ 0)
        × (Whole out.old
            → Under f.now t.now tables.now.plan.roles tables.now.plan.ranges y out.old.nregs
              × (y.tests.id < out.old.nblocks))
    }
    ensures {
        Sized out.new
        × Tried f.now t.now tables.now.plan.roles tables.now.plan.ranges y out.old out.new true
    }
{
    let r = &tables.plan.roles;
    let after = build::label(out);
    build::start(out, after);
    let no_sums = Final {
        tips: [y.all; SUMS],
        totals: [y.all; SUMS],
    };
    let ok = restore(f, t, tables, out, &no_sums, y.all);
    build::end(out, after, Term::Jump { to: t.exit });
    build::start(out, y.tests);
    let some = require(out, y.tests, test(Cond::Ne, y.all, imm(0)), t.head);
    let counted = require_count(t, r, out, some, y.count);
    let here = require_starts(f, t, r, out, counted);
    let to = if ok { after } else { t.head };
    build::end(out, here, Term::Jump { to });
    ok
}
