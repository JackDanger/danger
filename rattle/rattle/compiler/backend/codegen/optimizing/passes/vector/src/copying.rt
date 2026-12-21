// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Writes a block of the source to the new function as it stands.

ghost { from Rattle.expand_theory.specs.Running use Begun, FilledBy, LeavesBy, Tabled };
ghost { from Rattle.lower_build.specs.Emits use Whole };
ghost { from Rattle.lower_build.specs.Written use block_code };
ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid.specs.Shape use Shaped, Within as InTable };
ghost { from Rattle.vector.specs.Readers use Copied, Noted, old_of };
ghost { from Rattle.vector.specs.Sizes use TablesSized };

use crate::{Tables, wide};
use ids::{Label, Run};
use mid::{Func, LaneSet, Term};
use mid_func::build;

pub fn copy_rows(f: &Func, out: &mut Func, insts: Run)
    requires {
        Sized f.now
        × Shaped f.now
        × Sized out.old
        × InTable insts f.now.ninsts
        × (Whole out.old → Tabled f.now out.old)
    }
    ensures { Sized out.new × Copied f.now out.old out.new insts.first insts.len }
{
    let row_end = insts.first + insts.len;
    for row in insts.first..row_end {
        build::push(out, f.insts[row as usize]);
    }
    let _kept = row_end; // The loop's invariant reads this.
}

pub fn copy_end(f: &Func, out: &mut Func, block: Label)
    requires {
        Sized f.now
        × Shaped f.now
        × Sized out.old
        × (block.id < f.now.nblocks)
        × Begun out.old block.id
        × (Whole out.old → Tabled f.now out.old)
    }
    ensures {
        Sized out.new
        × LeavesBy f.now (old_of f.now) out.old out.new block.id (block_code f.now block.id).1
    }
{
    match f.blocks[block.id as usize].term {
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
            build::end(out, block, end);
        }
        term => build::end(out, block, term),
    }
}

/// Writes the block, and returns whether it now jumps to a wide loop or, with `holds`, to a copy
/// that holds cells.
pub fn copy_block<'a>(
    f: &'a Func,
    out: &'a mut Func,
    set: &'a LaneSet,
    t: &mut Tables,
    block: Label,
    holds: bool,
) -> bool
    requires {
        Sized f.now
        × Shaped f.now
        × Sized out.old
        × (block.id < f.now.nblocks)
        × (Whole out.old → Tabled f.now out.old)
        × TablesSized t.old
        × Noted f.now t.old
    }
    ensures {
        Sized out.new
        × FilledBy f.now (old_of f.now) out.old out.new block.id
        × TablesSized t.new
        × Noted f.now t.new
    }
{
    let source = &f.blocks[block.id as usize];
    build::start(out, block);
    copy_rows(f, out, source.insts);
    if let Term::Jump { to } = source.term {
        return wide::jump(f, out, set, t, block, to, holds);
    }
    copy_end(f, out, block);
    false
}
