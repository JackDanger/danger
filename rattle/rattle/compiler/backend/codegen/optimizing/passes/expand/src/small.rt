// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A step of `simplify`: a switch whose arms only compute and meet again becomes tests, which later
//! steps can flatten, if it has few cases or few arms. One whose keys keep it from a table gets a
//! guard instead. Which switches is a search.

ghost { from Rattle.expand_theory.specs.Expanded use Expanded };
ghost { from Rattle.expand_theory.specs.Running use Begun, Filled, Leaves, Tabled };
ghost { from Rattle.mid.specs.Graph use end_of, graph };
ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid.specs.Shape use Shaped };
ghost { from Rattle.mid.specs.TheConstants use BLOCKS };
ghost { from Rattle.mid.types use Term };

use crate::emit::has_room;
use crate::known::same_end;
use crate::picks::{are_closed, may_be_table, table_join, wants_mask, wrap_for};
use crate::switch::guarded::Guard;
use crate::switch::{guarded, masks};
use crate::{copy_tables, switch};
use ids::{Label, Run};
use mid::{BLOCKS, Block, Func, INSTS, Inst, LISTS, Operand, Otherwise, Reg, Term};
use mid_func::build;

const MAX_CASES: u32 = 4;

/// How many jumps an arm may take to where the arms meet.
const MAX_JUMPS: u32 = 4;

/// A longer arm is not worth a look.
const MAX_ROWS: u32 = 24;

/// Whether the block is short, and only computes.
fn is_quiet(f: &Func, b: Label) -> bool {
    let insts = f.blocks[b.id as usize % BLOCKS].insts;
    if insts.len > MAX_ROWS {
        return false;
    }
    for k in 0..insts.len {
        match f.insts[(insts.first as usize + k as usize) % INSTS] {
            Inst::Store { .. } | Inst::Copy { .. } | Inst::Bulk { .. } | Inst::Call { .. } => {
                return false;
            }
            _ => {}
        }
    }
    true
}

/// Whether the way from `from` comes to `to` by jumps alone, through blocks that only compute.
fn comes_to(f: &Func, from: Label, to: Label) -> bool {
    let mut at = from;
    for counter in 0..MAX_JUMPS {
        if at.id == to.id {
            return true;
        }
        let Term::Jump { to: next } = f.blocks[at.id as usize % BLOCKS].term else {
            return false;
        };
        if !is_quiet(f, at) {
            return false;
        }
        at = next;
    }
    at.id == to.id
}

/// Whether the arms only compute, and meet again.
fn rejoins(f: &Func, cases: Run, otherwise: Label) -> bool {
    let mut meet = otherwise;
    for counter in 0..MAX_JUMPS {
        let mut all = true;
        for k in 0..cases.len {
            all &= comes_to(
                f,
                f.cases[(cases.first as usize + k as usize) % LISTS].to,
                meet,
            );
        }
        if all {
            return true;
        }
        let Term::Jump { to } = f.blocks[meet.id as usize % BLOCKS].term else {
            return false;
        };
        if !is_quiet(f, meet) {
            return false;
        }
        meet = to;
    }
    false
}

/// Whether the first case and the last go different ways, or are too few for a mask. A test for a
/// larger set of values waits for `FewArms`.
fn has_arms(f: &Func, cases: Run) -> bool {
    let first = cases.first as usize;
    let last = first + cases.len as usize + LISTS - 1;
    cases.len == 2 || f.cases[first % LISTS].to.id != f.cases[last % LISTS].to.id
}

fn is_small(f: &Func, term: Term) -> bool {
    match term {
        Term::Switch {
            cases,
            otherwise: Otherwise::Goto { to },
            ..
        } => cases.len <= MAX_CASES && has_arms(f, cases) && rejoins(f, cases, to),
        _ => false,
    }
}

/// The most arms of a switch that masks tell apart.
const ARMS: usize = 4;

/// Arms that only compute and meet again, but for at most one, which is tested first.
#[derive(Clone, Copy)]
struct Meeting {
    apart: Option<Label>,
}

/// The blocks to which a switch leads, its default first.
#[derive(Drop)]
struct Arms {
    to: [Label; ARMS],
    len: usize,
}

impl Arms {
    /// Returns false if there is no room for a new block.
    fn note(&mut self, b: Label) -> bool {
        for k in 0..ARMS {
            if k < self.len && self.to[k].id == b.id {
                return true;
            }
        }
        if self.len >= ARMS {
            return false;
        }
        self.to[self.len] = b;
        self.len += 1;
        true
    }

    /// Whether the arms meet at the block. One may stay apart where two others are left to meet.
    fn meeting_at(&self, f: &Func, meet: Label) -> Option<Meeting> {
        let mut apart = None;
        for k in 0..ARMS {
            if k >= self.len || comes_to(f, self.to[k], meet) {
                continue;
            }
            if apart.is_some() || self.len < 3 {
                return None;
            }
            apart = Some(self.to[k]);
        }
        Some(Meeting { apart })
    }

    /// Whether the arms meet at a block on the way from `arm`.
    fn meeting_after(&self, f: &Func, arm: Label) -> Option<Meeting> {
        let mut meet = arm;
        for counter in 0..MAX_JUMPS {
            if let Some(found) = self.meeting_at(f, meet) {
                return Some(found);
            }
            let Term::Jump { to } = f.blocks[meet.id as usize % BLOCKS].term else {
                return None;
            };
            if !is_quiet(f, meet) {
                return None;
            }
            meet = to;
        }
        None
    }
}

fn arms_of(f: &Func, b: Label, cases: Run, otherwise: Otherwise) -> Option<Arms> {
    let mut arms = Arms {
        to: [b; ARMS],
        len: 0,
    };
    if let Otherwise::Goto { to } = otherwise {
        arms.note(to);
    }
    for k in 0..cases.len {
        if !arms.note(masks::case_at(f, cases, k).to) {
            return None;
        }
    }
    Some(arms)
}

/// How the arms meet, where masks pay. The default is tested last, so it cannot stay apart.
fn meeting_of_sets(f: &Func, b: Label, cases: Run, otherwise: Otherwise) -> Option<Meeting> {
    if !masks::has_room(f) || !masks::in_reach(f, cases) {
        return None;
    }
    let arms = arms_of(f, b, cases, otherwise)?;
    let found = match arms.meeting_after(f, arms.to[0]) {
        Some(found) => found,
        None => arms.meeting_after(f, arms.to[1])?,
    };
    if let (Otherwise::Goto { to }, Some(apart)) = (otherwise, found.apart) {
        if to.id == apart.id {
            return None;
        }
    }
    masks::row_to_test(f, cases, otherwise, found.apart, false)?;
    Some(found)
}

/// The most cases of a match on an enum that becomes tests.
const MAX_VARIANTS: u32 = 5;

/// Whether an arm takes an address in the image, as of a text. Such a match is left for `columns`.
fn takes_address(f: &Func, cases: Run) -> bool {
    for k in 0..cases.len {
        let insts = f.blocks[masks::case_at(f, cases, k).to.id as usize % BLOCKS].insts;
        for row in 0..insts.len {
            if let Inst::Address { .. } = f.insts[(insts.first as usize + row as usize) % INSTS] {
                return true;
            }
        }
    }
    false
}

fn stops(f: &Func, b: Label) -> bool {
    matches!(f.blocks[b.id as usize % BLOCKS].term, Term::Stuck)
}

/// Where the block goes on, by a jump or past a check that stops the program, if it only computes.
fn next_of(f: &Func, b: Label) -> Option<Label> {
    if !is_quiet(f, b) {
        return None;
    }
    match f.blocks[b.id as usize % BLOCKS].term {
        Term::Jump { to } => Some(to),
        Term::Branch { yes, no, .. } => {
            if stops(f, yes) {
                Some(no)
            } else if stops(f, no) {
                Some(yes)
            } else {
                None
            }
        }
        _ => None,
    }
}

/// Whether the switch has two arms, which meet after a block or two, with a check or none.
fn is_pair(f: &Func, b: Label, cases: Run) -> bool {
    let Some(arms) = arms_of(f, b, cases, Otherwise::Stuck) else {
        return false;
    };
    let (Some(x), Some(y)) = (next_of(f, arms.to[0]), next_of(f, arms.to[1])) else {
        return false;
    };
    let (far, other) = (next_of(f, x).unwrap_or(x), next_of(f, y).unwrap_or(y));
    arms.len == 2 && (x.id == other.id || y.id == far.id || far.id == other.id)
}

/// How the arms meet, where masks pay or the switch is a small match on an enum, which has no
/// default.
fn meeting_of_arms(f: &Func, b: Label, cases: Run, otherwise: Otherwise) -> Option<Meeting> {
    let found = meeting_of_sets(f, b, cases, otherwise);
    let Otherwise::Stuck = otherwise else {
        return found;
    };
    let first = masks::case_at(f, cases, 0).to;
    if found.is_none()
        && cases.len <= MAX_VARIANTS
        && (rejoins(f, cases, first) || is_pair(f, b, cases))
        && !takes_address(f, cases)
    {
        return Some(Meeting { apart: None });
    }
    found
}

/// Which switches become tests.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Which {
    FewCases,
    FewArms,
}

/// How far above a switch the line that writes its key is looked for.
const MAX_ABOVE: usize = 48;

/// Whether a select of two numbers writes the key, so that tests of it are tests of what it compares.
fn is_selected(f: &Func, b: Label, key: Reg) -> bool {
    let insts = f.blocks[b.id as usize % BLOCKS].insts;
    let end = (insts.first as usize).saturating_add(insts.len as usize);
    let end = end.min(f.ninsts).min(INSTS);
    for row in end.saturating_sub(MAX_ABOVE)..end {
        let inst = f.insts[row];
        if let Inst::Select {
            dst,
            yes: Operand::Imm { .. },
            no: Operand::Imm { .. },
            ..
        } = inst
        {
            if dst.id == key.id {
                return true;
            }
        }
    }
    false
}

/// How the arms meet, if the block ends in such a switch.
fn meeting_below(f: &Func, b: Label, which: Which) -> Option<Meeting> {
    let term = f.blocks[b.id as usize % BLOCKS].term;
    let Term::Switch {
        on,
        cases,
        otherwise,
    } = term
    else {
        return None;
    };
    let waited = may_be_table(f, cases);
    match which {
        Which::FewCases if waited => None,
        Which::FewArms if cases.len <= MAX_CASES && is_selected(f, b, on) => {
            Some(Meeting { apart: None })
        }
        Which::FewArms if table_join(f, term).is_some() => meeting_of_sets(f, b, cases, otherwise),
        Which::FewArms if !waited || !is_small(f, term) => meeting_of_arms(f, b, cases, otherwise),
        _ if is_small(f, term) => Some(Meeting { apart: None }),
        _ => None,
    }
}

/// What becomes of a switch.
#[derive(Clone, Copy)]
enum Plan {
    Tests { first: Option<Label> },
    Guarded { guard: Guard },
}

/// The guard after which a table can take the switch. Keys are moved before the first walk, and
/// gaps are masked once the arms lie bare.
fn guard_below(f: &Func, b: Label, which: Which) -> Option<Guard> {
    let term = f.blocks[b.id as usize % BLOCKS].term;
    let Term::Switch {
        cases,
        otherwise,
        ..
    } = term
    else {
        return None;
    };
    if !masks::has_room(f) {
        return None;
    }
    match which {
        Which::FewCases if !is_small(f, term) || are_closed(f, cases) => wrap_for(f, cases),
        Which::FewArms if wants_mask(f, cases, otherwise) => Some(Guard::Mask),
        _ => None,
    }
}

fn plan_below(f: &Func, b: Label, which: Which) -> Option<Plan> {
    if let Some(guard) = guard_below(f, b, which) {
        return Some(Plan::Guarded { guard });
    }
    let first = meeting_below(f, b, which)?.apart;
    Some(Plan::Tests { first })
}

fn end_switch(
    f: &Func,
    out: &mut Func,
    block: Label,
    on: Reg,
    cases: Run,
    otherwise: Otherwise,
    plan: Plan,
)
    requires {
        Sized f.now
        × Sized out.old
        × (block.id < BLOCKS)
        × Begun out.old block.id
        × (cases.first + cases.len ≤ f.now.ncases)
    }
    ensures {
        Sized out.new
        × Leaves out.old out.new block.id (end_of f.now (Term.Switch on cases otherwise))
    }
{
    match plan {
        Plan::Tests { first } => switch::choose(f, out, block, on, cases, otherwise, first),
        Plan::Guarded { guard } => guarded::choose(f, out, block, on, cases, otherwise, guard),
    }
}

fn has_one(f: &Func, which: Which) -> bool
    requires { Sized f.now }
{
    for b in 0..f.nblocks {
        if plan_below(f, Label { id: b as u32 }, which).is_some() {
            return true;
        }
    }
    false
}

fn block(f: &Func, label: Label, out: &mut Func, which: Which)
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
    let found = plan_below(f, label, which);
    let plan = found.unwrap_or(Plan::Tests { first: None });
    match term {
        Term::Switch {
            on,
            cases,
            otherwise,
        } if found.is_some() && has_room(out) => {
            end_switch(f, out, label, on, cases, otherwise, plan)
        }
        _ => same_end(f, label, out),
    }
}

/// Writes `f` to `out`, unless it has no such switch. Returns whether it did.
pub fn as_tests(f: &Func, out: &mut Func, which: Which) -> bool
    requires { Sized f.now × Shaped f.now × Sized out.old }
    ensures { Sized out.new × (result ≡ true → Expanded (graph f.now) (graph out.new)) }
{
    if !has_one(f, which) {
        return false;
    }
    copy_tables(f, out);
    for b in 0..f.nblocks {
        block(f, Label { id: b as u32 }, out, which);
    }
    !out.full
}
