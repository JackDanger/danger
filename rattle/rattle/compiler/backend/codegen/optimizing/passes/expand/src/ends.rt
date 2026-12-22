// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A step of `simplify`: a branch moves to a block of its own, to which its block jumps, so that a
//! later step can copy it. The caller says which branches.

ghost { from Rattle.expand_theory.specs.Expanded use Expanded };
ghost { from Rattle.expand_theory.specs.Running use Begun, Filled, Leaves, Tabled };
ghost { from Rattle.mid.specs.Graph use branch, graph };
ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid.specs.Shape use Shaped };
ghost { from Rattle.mid.specs.TheConstants use BLOCKS };

use crate::copy_tables;
use crate::known::same_end;
use ids::Label;
use mid::{BLOCKS, Block, Func, Term, Test};
use mid_func::build;

fn end_apart(out: &mut Func, block: Label, test: Test, yes: Label, no: Label)
    requires { Sized out.old × (block.id < BLOCKS) × Begun out.old block.id }
    ensures { Sized out.new × Leaves out.old out.new block.id (branch test yes.id no.id) }
{
    let to = build::label(out);
    build::end(out, block, Term::Jump { to });
    build::start(out, to);
    build::end(out, to, Term::Branch { test, yes, no });
}

fn block(f: &Func, label: Label, out: &mut Func, is_wanted: bool)
    requires {
        Sized f.now
        × Shaped f.now
        × Sized out.old
        × (label.id < f.now.nblocks)
        × (out.old.full ≡ false → Tabled f.now out.old)
    }
    ensures { Sized out.new × Filled f.now out.old out.new label.id }
{
    let Block { insts, term } = f.blocks[label.id as usize];
    build::start(out, label);
    for row in insts.first..insts.first + insts.len {
        build::push(out, f.insts[row as usize]);
    }
    match term {
        Term::Branch { test, yes, no } if is_wanted => end_apart(out, label, test, yes, no),
        _ => same_end(f, label, out),
    }
}

/// Writes `f` to `out`, with the branches of the wanted blocks apart. Returns whether `out` is
/// whole.
pub fn part(f: &Func, out: &mut Func, wanted: &[bool; BLOCKS]) -> bool
    requires { Sized f.now × Shaped f.now × Sized out.old }
    ensures { Sized out.new × (result ≡ true → Expanded (graph f.now) (graph out.new)) }
{
    copy_tables(f, out);
    for b in 0..f.nblocks {
        block(f, Label { id: b as u32 }, out, wanted[b]);
    }
    !out.full
}
