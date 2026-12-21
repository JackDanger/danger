// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The search: how the answer of a comparison is used. Selects pay where it ends as a value. Where
//! it picks among ways that do more, threading takes each test straight to its way.

ghost { from Rattle.simplify.specs.Kept use Good };
ghost { from Rattle.simplify.specs.View use Analyzed };
ghost { from Rattle.simplify.specs.Walk.Lookup use SeenIn, TestIn, tested_of };
ghost { from Rattle.simplify.specs.Walk.Pending use UseIn };

use crate::analyses::Analyses;
use crate::ssa::roles::Roles;
use crate::walk::deciding::lookup::arms::moved_to;
use crate::walk::deciding::lookup::chain::{is_arm, successor, tested_by};
use crate::walk::deciding::lookup::region::{compares, meeting};
use ids::Label;
use mid::{BLOCKS, Func, Inst, Operand, Reg, Term, Test};
use mid_func::regs::{edge, edges};

/// The most blocks that are read past a comparison.
const MAX_LINKS: usize = 16;

/// The most branches that are read past, as where a later field is compared if the first ties.
const MAX_BRANCHES: u32 = 12;

#[derive(Clone, Copy)]
enum Use {
    Untested,
    Value,
    /// A branch that stays. With `is_shared` the answer goes on past it, or meets others before it.
    /// `meets` is where its ways meet, if an arm jumps there.
    Branch {
        is_shared: bool,
        meets: Option<Label>,
    },
    Switch,
}

/// The blocks that were read. Each of their phis is taken to hold the answer, or what it picked.
#[derive(Drop)]
struct Seen {
    blocks: [Label; MAX_LINKS],
    len: usize,
}

fn reads_phi_to(f: &Func, roles: &Roles, b: Label, r: Reg) -> bool
    requires { Good f.now × (b.id < f.now.nblocks) × (r.id < f.now.nregs) }
{
    match moved_to(f, b, r) {
        Operand::Reg { reg: from } => roles.is_phi(from),
        Operand::Imm { .. } => false,
    }
}

impl Seen {
    fn picked(&self, f: &Func, roles: &Roles, r: Reg) -> bool
        requires { Good f.now × SeenIn f.now self.now × (r.id < f.now.nregs) }
    {
        for k in 0..self.len {
            if reads_phi_to(f, roles, self.blocks[k], r) {
                return true;
            }
        }
        false
    }

    fn is_tested_by(&self, f: &Func, roles: &Roles, term: &Term) -> bool
        requires { Good f.now × SeenIn f.now self.now × TestIn f.now (tested_of term.now) }
    {
        match tested_by(term) {
            Some(key) => self.picked(f, roles, key),
            None => false,
        }
    }

    /// Whether the block moves what was picked.
    fn goes_on_in(&self, f: &Func, roles: &Roles, b: Label) -> bool
        requires { Good f.now × SeenIn f.now self.now × (b.id < f.now.nblocks) }
    {
        let insts = f.blocks[b.id as usize].insts;
        for k in insts.first..insts.first + insts.len {
            let inst = f.insts[k as usize];
            if let Inst::Move { src, .. } = inst {
                if let Operand::Reg { reg } = src {
                    if self.picked(f, roles, reg) {
                        return true;
                    }
                }
            }
        }
        false
    }
}

/// Whether both ways are short and meet at once, so that the branch may become selects.
fn is_short_diamond(f: &Func, yes: Label, no: Label) -> bool
    requires { Good f.now × (yes.id < f.now.nblocks) × (no.id < f.now.nblocks) }
{
    is_arm(f, yes) && is_arm(f, no) && successor(f, yes).id == successor(f, no).id
}

/// Whether the jump of `arm` goes to where ways from `b` meet.
fn jumps_to_meeting(f: &Func, a: &Analyses, b: Label, arm: Label) -> bool
    requires { Good f.now × Analyzed a.now f.now × (arm.id < f.now.nblocks) }
{
    let to = successor(f, arm);
    to.id != arm.id
        && a.graph.npreds(to) > 1
        && a.dom.idom[to.id as usize].id == b.id
        && !a.loops.is_head[to.id as usize]
}

/// How a branch that does more than pick uses the answer.
fn at_branch(f: &Func, a: &Analyses, at: Label, is_shared: bool) -> Use
    requires { Good f.now × Analyzed a.now f.now × (at.id < f.now.nblocks) }
    ensures { UseIn f.now result }
{
    let Term::Branch { yes, no, .. } = f.blocks[at.id as usize].term else {
        return Use::Switch;
    };
    if is_short_diamond(f, yes, no) {
        return Use::Value;
    }
    let meets = if jumps_to_meeting(f, a, at, yes) {
        Some(successor(f, yes))
    } else if jumps_to_meeting(f, a, at, no) {
        Some(successor(f, no))
    } else {
        None
    };
    Use::Branch { is_shared, meets }
}

/// How what is picked at `merge` is used, up to a branch that stays. `has_met` says that other
/// answers come there too.
fn after(f: &Func, a: &Analyses, roles: &Roles, merge: Label, has_met: bool) -> Use
    requires { Good f.now × Analyzed a.now f.now × (merge.id < f.now.nblocks) }
    ensures { UseIn f.now result }
{
    let mut seen = Seen {
        blocks: [merge; MAX_LINKS],
        len: 0,
    };
    let mut at = merge;
    let mut is_shared = has_met;
    let mut found = Use::Untested;
    while seen.len < MAX_LINKS && !a.loops.is_head[at.id as usize] {
        seen.blocks[seen.len] = at;
        seen.len += 1;
        let term = &f.blocks[at.id as usize].term;
        if edges(term) == 0 {
            return found;
        }
        if let Term::Jump { to } = *term {
            is_shared |= a.graph.npreds(to) > 1;
            at = to;
            continue;
        }
        let is_tested = seen.is_tested_by(f, roles, term);
        let next = meeting(f, a, at);
        if next.id == at.id {
            if !is_tested {
                return found;
            }
            is_shared |= seen.goes_on_in(f, roles, edge(f, term, 0))
                || seen.goes_on_in(f, roles, edge(f, term, edges(term) - 1));
            return at_branch(f, a, at, is_shared);
        }
        if is_tested {
            found = Use::Value;
        }
        at = next;
    }
    found
}

/// The last use of what is picked at `merge`, past branches whose ways meet again.
fn last_use(f: &Func, a: &Analyses, roles: &Roles, merge: Label) -> Use
    requires { Good f.now × Analyzed a.now f.now × (merge.id < f.now.nblocks) }
{
    let mut found = after(f, a, roles, merge, false);
    for counter in 0..MAX_BRANCHES {
        let Use::Branch {
            meets: Some(next),
            ..
        } = found
        else {
            break;
        };
        match after(f, a, roles, next, true) {
            Use::Untested => break,
            later => found = later,
        }
    }
    found
}

/// Whether the block compares floats, whose three tests threading cannot join.
fn tests_floats(f: &Func, b: Label) -> bool {
    let term = f.blocks[b.id as usize % BLOCKS].term;
    match term {
        Term::Branch {
            test: Test::Float { .. },
            ..
        } => true,
        _ => false,
    }
}

/// Whether selects should pick what the ways from `b` into `merge` do.
pub fn suits_selects(f: &Func, a: &Analyses, roles: &Roles, b: Label, merge: Label) -> bool
    requires { Good f.now × Analyzed a.now f.now × (merge.id < f.now.nblocks) }
{
    match last_use(f, a, roles, merge) {
        Use::Untested | Use::Value => true,
        Use::Branch { is_shared, .. } => !is_shared || tests_floats(f, b),
        Use::Switch => false,
    }
}

/// Whether the function has a comparison that suits selects.
pub fn is_likely(f: &Func, a: &Analyses, roles: &Roles) -> bool
    requires { Good f.now × Analyzed a.now f.now }
{
    for i in 0..a.graph.norder {
        let b = a.graph.order[i];
        if compares(f, a, b) {
            let merge = meeting(f, a, b);
            if merge.id != b.id && suits_selects(f, a, roles, b, merge) {
                return true;
            }
        }
    }
    false
}
