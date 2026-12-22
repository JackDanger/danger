// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A step of `simplify`: a run of a block's lines moves to a block of its own, so that a later step
//! can copy it. The caller says which lines.

ghost { from Rattle.expand_theory.specs.Expanded use Expanded };
ghost { from Rattle.expand_theory.specs.Lemmas.Blocks use Lined };
ghost {
  from Rattle.expand_theory.specs.Running use Begun, Expands, Filled, LeavesIn, Plain, Tabled
};
ghost { from Rattle.mid.specs.Graph use end_of, graph, plain };
ghost { from Rattle.mid.specs.Grown use Sized, block_row };
ghost { from Rattle.mid.specs.Shape use Shaped };
ghost { from Rattle.mid.specs.TheConstants use BLOCKS };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::copy_tables;
use ids::{Label, Run};
use mid::{BLOCKS, Block, Func, Inst, Term};
use mid_func::build;

/// Ends the block with a jump to a new one, which starts with the line. Returns the new block.
fn apart(out: &mut Func, block: Label, inst: Inst) -> Label
    requires { Sized out.old × (block.id < BLOCKS) × Begun out.old block.id × Plain inst }
    ensures {
        Sized out.new
        × (result.id < BLOCKS)
        × Begun out.new result.id
        × Expands out.old out.new block.id result.id (plain inst)
    }
{
    let to = build::label(out);
    build::end(out, block, Term::Jump { to });
    build::start(out, to);
    build::push(out, inst);
    to
}

/// Whether the row is the first of the run or the first after it.
fn is_cut(cut: Run, row: u32) -> bool {
    cut.len > 0 && row >= cut.first && (row == cut.first || row - cut.first == cut.len)
}

/// The lines on words, before which a block is cut.
fn may_start(inst: Inst) -> bool
    ensures { T result → Plain inst }
{
    match inst {
        Inst::Move { .. }
        | Inst::Bin { .. }
        | Inst::Div { .. }
        | Inst::Un { .. }
        | Inst::Zext { .. }
        | Inst::Sext { .. }
        | Inst::Set { .. }
        | Inst::Select { .. }
        | Inst::Lea { .. }
        | Inst::Load { .. }
        | Inst::Store { .. } => true,
        _ => false,
    }
}

/// Returns the block that holds the line.
fn line(out: &mut Func, block: Label, inst: Inst, is_cut: bool) -> Label
    requires { Sized out.old × (block.id < BLOCKS) × Begun out.old block.id }
    ensures {
        Sized out.new
        × (result.id < BLOCKS)
        × Begun out.new result.id
        × Lined out.old out.new block.id result.id inst
    }
{
    if is_cut && may_start(inst) {
        return apart(out, block, inst);
    }
    build::push(out, inst);
    block
}

/// Ends the block `at` as the source's block `label` ends.
fn end_in(f: &Func, label: Label, at: Label, out: &mut Func)
    requires {
        Sized f.now
        × Shaped f.now
        × Sized out.old
        × (label.id < f.now.nblocks)
        × Begun out.old at.id
        × (out.old.full ≡ false → Tabled f.now out.old)
        × (at.id < BLOCKS)
    }
    ensures {
        Sized out.new
        × LeavesIn f.now out.old out.new at.id (end_of f.now (block_row f.now label.id).term)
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
            build::end(out, at, end)
        }
        end => build::end(out, at, end),
    }
}

fn block(f: &Func, label: Label, out: &mut Func, cut: Run)
    requires {
        Sized f.now
        × Shaped f.now
        × Sized out.old
        × (label.id < f.now.nblocks)
        × (out.old.full ≡ false → Tabled f.now out.old)
    }
    ensures { Sized out.new × Filled f.now out.old out.new label.id }
{
    let Block { insts, .. } = f.blocks[label.id as usize];
    build::start(out, label);
    let mut at = label;
    for row in insts.first..insts.first + insts.len {
        at = line(out, at, f.insts[row as usize], is_cut(cut, row));
    }
    end_in(f, label, at, out);
}

/// Writes `f` to `out`. A block is cut before the first row of its run in `cuts` and after the last,
/// where a line on words follows. Returns whether `out` is whole.
pub fn part(f: &Func, out: &mut Func, cuts: &[Run; BLOCKS]) -> bool
    requires { Sized f.now × Shaped f.now × Sized out.old }
    ensures { Sized out.new × (result ≡ true → Expanded (graph f.now) (graph out.new)) }
{
    copy_tables(f, out);
    for b in 0..f.nblocks {
        block(f, Label { id: b as u32 }, out, cuts[b]);
    }
    !out.full
}
