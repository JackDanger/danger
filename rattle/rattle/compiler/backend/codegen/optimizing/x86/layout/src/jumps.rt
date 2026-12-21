// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A block as code: its instructions, and the jumps that take the place of its edges.

ghost { from Rattle.block_order.specs.Shape use link_of, row_of };
ghost { from Rattle.ids.specs.Rows use rows };
ghost { from Rattle.wide_low.specs.Graph use end_of, jcc };
ghost { from Rattle.wide_low.specs.Quiet use Lands };
ghost { from Rattle.wide_run.specs.Places use Places };
ghost { from Rattle.wide_x64_low.specs.Low use graph };
ghost { from Rattle.x64_asm.specs.TheConstants use LABELS };
ghost {
  from Rattle.x64_layout.specs.View use
    BlockAt, Fresh, Reaches, Ready as Ready_, Sits, Stands, TableWrote, TailOf, code_of
};
ghost { from Rattle.x64_layout_theory.specs.Agrees use Layout };
ghost {
  from Rattle.x64_layout_theory.specs.Running use
    Did, Dispatches, Hands, Leaves, Plain, Room, Runs, Unmakes
};
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use Passes as T };
ghost { from std.Option use some };

use crate::emit::{push, push_inst, push_op};
use crate::frame::Frame;
use crate::{lower_inst, steps};
use block_order::graph;
use block_order::graph::jump_target;
use block_order::order::Link;
use ids::{FnId, Label, Run, Signatures};
use ids_func::stack_words;
use machine::{Reg, Scale, Width};
use wide_low::BLOCKS;
use wide_x64_low::{Func, Term};
use x64::{AluOp, Cond, Inst, Mem, Op, Rm};
use x64_asm::{Code, Item};
use x64_support::negated;

/// What emitting a block needs.
#[derive(Drop)]
pub struct LayoutCx<'a> {
    pub f: &'a Func,
    pub sigs: &'a Signatures,
    pub frame: Frame,
    /// How hot each block is, by `order::rank`.
    pub ranks: &'a [u32; BLOCKS],
    /// For a block that ends in a table, the table's label.
    pub tables: &'a [Label; BLOCKS],
    /// The rows of the calls that need no `vzeroupper`.
    pub clean: &'a [bool; wide_low::INSTS],
    /// The blocks whose return needs none.
    pub ends_clean: &'a [bool; BLOCKS],
}

/// How many blocks may be copied, one after another, in place of a jump.
const MAX_DUPLICATION_DEPTH: u32 = 2;

/// The same on the way to a jump through a table, which is predicted better where it has copies.
const DEPTH_TO_TABLE: u32 = 4;

/// How many blocks may be copied after this one. A branch leaves its colder way to be reached.
fn duplication_depth(cx: &LayoutCx, block: Label) -> u32 {
    let mut at = block;
    for step in 0..DEPTH_TO_TABLE + 2 {
        at = match cx.f.blocks[at.id as usize % BLOCKS].term {
            Term::Jmp { to } => to,
            Term::Jcc { yes, no, .. } => {
                let rank = |b: Label| cx.ranks[b.id as usize % BLOCKS];
                if rank(yes) < rank(no) { yes } else { no }
            }
            Term::Table { .. } => return DEPTH_TO_TABLE,
            _ => break,
        };
    }
    MAX_DUPLICATION_DEPTH
}

fn falls_into(next: Link, to: Label) -> bool
    ensures { T result → link_of next ≡ some to.id }
{
    match next {
        Link::End => false,
        Link::To { block } => block.id == to.id,
    }
}

/// Writes a conditional jump if the targets differ, and gives the target that is still to reach.
/// Where neither falls through, that is the colder one.
fn branch(cx: &LayoutCx, cond: Cond, yes: Label, no: Label, next: Link, out: &mut Code) -> Label
    requires {
        Sits cx.now.sigs.now cx.now.f.now cx.now.frame
        × (yes.id < cx.now.f.now.nblocks)
        × (no.id < cx.now.f.now.nblocks)
        × Room out.old
        × Fresh cx.now.f.now cx.now.tables.now out.old
    }
    ensures {
        Plain LABELS out.old out.new
        × Room out.new
        × (result.id < cx.now.f.now.nblocks)
        × ((π : ℕ → Places) (F : Layout) (last : _)
            → Reaches π cx.now.f.now F cx.now.tables.now out.new last (link_of next) (Some result)
            → (a b : ℕ) → Lands (graph cx.now.f.now) a yes.id
            → Lands (graph cx.now.f.now) b no.id
            → Leaves π
                (graph cx.now.f.now)
                F cx.now.f.now.nblocks out.old last
                (Stands π cx.now.f.now F cx.now.tables.now)
                (link_of next)
                (jcc cond a b))
    }
{
    let yes_is_colder = cx.ranks[yes.id as usize] < cx.ranks[no.id as usize];
    if yes.id == no.id {
        yes
    } else if falls_into(next, yes) || (!falls_into(next, no) && yes_is_colder) {
        let cond = negated(cond);
        push(out, Item::Jcc { cond, to: no });
        yes
    } else {
        push(out, Item::Jcc { cond, to: yes });
        no
    }
}

fn dispatch(label: Label, index: Reg, base: Reg, target: Reg, out: &mut Code)
    requires { Room out.old }
    ensures { Dispatches out.old out.new label index base target × Room out.new }
{
    let mem = Mem::Indexed {
        base,
        index,
        scale: Scale::X4,
        disp: 0,
    };
    push(out, Item::AddrOf { dst: base, label });
    push_op(
        out,
        Op::Movsxd {
            dst: target,
            src: Rm::Mem { mem },
        },
    );
    push_op(
        out,
        Op::Alu {
            op: AluOp::Add,
            w: Width::W64,
            dst: target,
            src: Rm::Reg { reg: base },
        },
    );
    push_inst(out, Inst::JmpTo { target });
}

/// The callee of a call that ends the block and the function, if it needs nothing of the frame.
fn tail_call(cx: &LayoutCx, block: Label) -> Option<FnId>
    requires { Sits cx.now.sigs.now cx.now.f.now cx.now.frame × (block.id < cx.now.f.now.nblocks) }
    ensures { TailOf cx.now.sigs.now cx.now.f.now cx.now.frame block.id result }
{
    let row = cx.f.blocks[block.id as usize];
    let Term::Ret = row.term else {
        return None;
    };
    if cx.frame.lowered || row.insts.len == 0 {
        return None;
    }
    let last = cx.f.insts[(row.insts.first + row.insts.len - 1) as usize];
    let wide_low::Inst::Call { callee } = last else {
        return None;
    };
    if cx.f.area > 0 && !cx.sigs.leaves[callee.id as usize] {
        return None;
    }
    // What stands in line has no function to jump to.
    let sig = cx.sigs.of[callee.id as usize];
    if sig.in_line || steps::suits(cx.sigs, sig) {
        return None;
    }
    let words = stack_words(cx.sigs, sig.params);
    if words == 0 { Some(callee) } else { None }
}

/// The frame as code that leaves sees it: where the upper halves are clean, it has none to clear.
fn leaving(frame: Frame, is_clean: bool) -> Frame
    ensures { (result.top ≡ frame.top) × (result.lowered ≡ frame.lowered) }
{
    let span = if is_clean { 16 } else { frame.span };
    Frame { span, ..frame }
}

fn hands_on(frame: Frame, callee: FnId, is_clean: bool, out: &mut Code)
    requires { Room out.old × (frame.top < 2 ^ 31) }
    ensures { Hands out.old out.new frame.top callee × Room out.new }
{
    leaving(frame, is_clean).leave_for(callee, out);
}

fn returns(frame: Frame, is_clean: bool, out: &mut Code)
    requires { Room out.old × (frame.top < 2 ^ 31) }
    ensures { Unmakes out.old out.new frame.lowered frame.top × Room out.new }
{
    leaving(frame, is_clean).leave(out);
}

/// Writes the block, and reaches its last target by falling through, a jump or a copy.
fn body_and_copies(cx: &LayoutCx, block: Label, next: Link, out: &mut Code)
    requires {
        Sits cx.now.sigs.now cx.now.f.now cx.now.frame
        × (block.id < cx.now.f.now.nblocks)
        × Room out.old
        × Fresh cx.now.f.now cx.now.tables.now out.old
    }
    ensures {
        Plain LABELS out.old out.new
        × Room out.new
        × ((π : ℕ → Places) (F : Layout)
            → Ready_ π cx.now.sigs.now cx.now.f.now cx.now.frame F
            → Runs π
                (graph cx.now.f.now)
                F cx.now.f.now.nblocks out.old out.new
                (Stands π cx.now.f.now F cx.now.tables.now)
                (link_of next)
                (code_of cx.now.f.now block.id))
    }
{
    let (mut at, mut copies) = (block, duplication_depth(cx, block));
    while let Some(to) = body(cx, at, next, out) {
        if falls_into(next, to) {
            return;
        }
        if copies == 0 || !graph::can_duplicate(cx.f, to) {
            push(out, Item::Jmp { to });
            return;
        }
        at = to;
        copies -= 1;
    }
}

/// Writes the kth line of the run, perhaps with the next, and returns how many it wrote.
fn lines_at(cx: &LayoutCx, insts: Run, k: u32, before: u32, out: &mut Code) -> u32
    requires {
        Sits cx.now.sigs.now cx.now.f.now cx.now.frame
        × (insts.first + insts.len ≤ cx.now.f.now.ninsts)
        × (k < before)
        × (before ≤ insts.len)
        × Room out.old
    }
    ensures {
        (0 < result)
        × (k + result ≤ before)
        × Room out.new
        × Plain LABELS out.old out.new
        × ((π : ℕ → Places) (F : Layout)
            → Ready_ π cx.now.sigs.now cx.now.f.now cx.now.frame F
            → (first : _)
            → Did π
                (graph cx.now.f.now)
                F cx.now.f.now.nblocks first out.old
                (take k (rows cx.now.f.now.insts insts))
            → Did π
                (graph cx.now.f.now)
                F cx.now.f.now.nblocks first out.new
                (take (k + result) (rows cx.now.f.now.insts insts)))
    }
{
    let row = (insts.first + k) as usize;
    let inst = &cx.f.insts[row];
    if k + 1 < before && steps::aimed(cx.sigs, inst, &cx.f.insts[row + 1], out) {
        return 2;
    }
    lower_inst::inst(cx.frame, cx.sigs, inst, cx.clean[row], out);
    1
}

/// Writes the block, and gives the target that is still to reach.
fn body(cx: &LayoutCx, block: Label, next: Link, out: &mut Code) -> Option<Label>
    requires {
        Sits cx.now.sigs.now cx.now.f.now cx.now.frame
        × (block.id < cx.now.f.now.nblocks)
        × Room out.old
        × Fresh cx.now.f.now cx.now.tables.now out.old
    }
    ensures {
        Plain LABELS out.old out.new
        × Room out.new
        × IfSome result (λ to. to.id < cx.now.f.now.nblocks)
        × ((π : ℕ → Places) (F : Layout) (last : _)
            → Ready_ π cx.now.sigs.now cx.now.f.now cx.now.frame F
            → Reaches π cx.now.f.now F cx.now.tables.now out.new last (link_of next) result
            → Runs π
                (graph cx.now.f.now)
                F cx.now.f.now.nblocks out.old last
                (Stands π cx.now.f.now F cx.now.tables.now)
                (link_of next)
                (code_of cx.now.f.now block.id))
    }
{
    let insts = cx.f.blocks[block.id as usize].insts;
    let tail = tail_call(cx, block);
    let before = if tail.is_some() {
        insts.len - 1
    } else {
        insts.len
    };
    let mut k = 0;
    while k < before {
        k += lines_at(cx, insts, k, before, out);
    }
    let Some(callee) = tail else {
        return end(cx, block, next, out);
    };
    let is_clean = cx.clean[(insts.first + before) as usize];
    hands_on(cx.frame, callee, is_clean, out);
    None
}

fn end(cx: &LayoutCx, block: Label, next: Link, out: &mut Code) -> Option<Label>
    requires {
        Sits cx.now.sigs.now cx.now.f.now cx.now.frame
        × (block.id < cx.now.f.now.nblocks)
        × Room out.old
        × Fresh cx.now.f.now cx.now.tables.now out.old
    }
    ensures {
        Plain LABELS out.old out.new
        × Room out.new
        × IfSome result (λ to. to.id < cx.now.f.now.nblocks)
        × ((π : ℕ → Places) (F : Layout) (last : _)
            → Ready_ π cx.now.sigs.now cx.now.f.now cx.now.frame F
            → Reaches π cx.now.f.now F cx.now.tables.now out.new last (link_of next) result
            → Leaves π
                (graph cx.now.f.now)
                F cx.now.f.now.nblocks out.old last
                (Stands π cx.now.f.now F cx.now.tables.now)
                (link_of next)
                (end_of cx.now.f.now (row_of cx.now.f.now block.id).term))
    }
{
    let f = cx.f;
    match f.blocks[block.id as usize].term {
        Term::Jmp { to } => Some(jump_target(f, to)),
        Term::Jcc { cond, yes, no } => {
            let (yes, no) = (jump_target(f, yes), jump_target(f, no));
            Some(branch(cx, cond, yes, no, next, out))
        }
        Term::JccEither {
            first,
            second,
            yes,
            no,
        } => {
            let to = jump_target(f, yes);
            push(out, Item::Jcc { cond: first, to });
            Some(branch(cx, second, to, jump_target(f, no), next, out))
        }
        Term::Table {
            index,
            base,
            target,
            ..
        } => {
            dispatch(cx.tables[block.id as usize], index, base, target, out);
            None
        }
        Term::Ret => {
            returns(cx.frame, cx.ends_clean[block.id as usize], out);
            None
        }
        // The theorem asks nothing of what runs here.
        Term::Trap => {
            push_inst(out, Inst::Ud2);
            None
        }
    }
}

impl LayoutCx<'_> {
    pub fn block(&self, block: Label, next: Link, out: &mut Code)
        requires {
            Sits self.now.sigs.now self.now.f.now self.now.frame
            × (block.id < self.now.f.now.nblocks)
            × Room out.old
            × Fresh self.now.f.now self.now.tables.now out.old
        }
        ensures {
            BlockAt self.now.sigs.now self.now.f.now self.now.frame self.now.tables.now out.old
              out.new block
              (link_of next)
            × Room out.new
        }
    {
        push(out, Item::Here { label: block });
        body_and_copies(self, block, next, out);
    }

    /// The block's table, where it ends in one.
    pub fn table(&self, block: Label, out: &mut Code)
        requires {
            Sits self.now.sigs.now self.now.f.now self.now.frame
            × (block.id < self.now.f.now.nblocks)
            × Room out.old
            × Fresh self.now.f.now self.now.tables.now out.old
        }
        ensures {
            TableWrote self.now.f.now self.now.tables.now out.old out.new block.id × Room out.new
        }
    {
        let term = &self.f.blocks[block.id as usize].term;
        let Term::Table { cases, .. } = *term else {
            return;
        };
        let table = self.tables[block.id as usize];
        push(out, Item::Here { label: table });
        for k in 0..cases.len {
            let to = graph::edge(self.f, term, k);
            push(out, Item::Entry { table, to });
        }
    }
}
