// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Gives a loop a copy for each state of a value that goes from number to number, as the state of a
//! scanner does. An edge that sets a number leads into that number's copy, and the next walks
//! decide the tests of the state. No cycle gets a second entry.

ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid.specs.TheConstants use BLOCKS };
ghost { from Rattle.mid_flow.specs.Tree use InOrder };
ghost { from Rattle.simplify.specs.Bounds.Copying use Grew };
ghost { from Rattle.simplify.specs.Renaming use EndsIn };
ghost { from Rattle.simplify.specs.Bounds.Unrolling use Turns };

use crate::analyses::climb::{Climb, Edge};
use crate::analyses::marks::Marks;
use crate::blocks::input_from;
use crate::branches::copies::redirect;
use crate::unroll::inputs::number_in;
use crate::unroll::peel::{Loop, Twins};
use crate::unroll::states::{Change, SETTERS, State, StateWriters, enter, entry_of, read_from};
use crate::unroll::unswitch::close;
use crate::values::eval;
use check_reshape::Origin;
use ids::Label;
use mid::{BLOCKS, Func, LISTS, Operand, Otherwise, Reg, Term, Test};
use mid_func::operand::{reg, same};
use support::run;

const STATES: usize = 5;

/// The most blocks and instructions of all the copies.
const MAX_COST: u32 = 480;

/// The blocks in `from` set the value on their edges to `to`, each to one of `numbers`. The first
/// number is the one with which the loop starts.
#[derive(Drop)]
pub struct Machine {
    from: [Label; SETTERS],
    sets: [usize; SETTERS],
    len: usize,
    to: Label,
    numbers: [u64; STATES],
    states: usize,
    /// For each state, those that a turn in it may set, a bit each.
    next: [u32; STATES],
}

impl Machine {
    fn state_of(&mut self, number: u64) -> Option<usize> {
        for k in 0..STATES {
            if k >= self.states {
                self.numbers[k] = number;
                self.states = k + 1;
            }
            if self.numbers[k] == number {
                return Some(k);
            }
        }
        None
    }

    /// Returns whether the edge agrees with those before it.
    fn note(&mut self, from: Label, to: Label, number: u64) -> bool {
        let Some(state) = self.state_of(number) else {
            return false;
        };
        if self.len >= SETTERS || (self.len > 0 && to.id != self.to.id) {
            return false;
        }
        self.from[self.len] = from;
        self.sets[self.len] = state;
        self.len += 1;
        self.to = to;
        true
    }

    /// Follows what the loop's blocks hand to the state. Returns whether each is the state or a
    /// number.
    fn trace(&mut self, turns: &Loop, w: &StateWriters, state: State) -> bool
        requires { Turns turns.now }
    {
        let g = &turns.analyses.graph;
        let mut ways = Climb::new();
        if !enter(g, w.roles, state.phi, &mut ways) {
            return false;
        }
        while let Some(Edge { from, to, value }) = ways.next(g) {
            if !turns.has(from) {
                continue;
            }
            let Some(input) = input_from(turns.f, from, value.phi) else {
                return false;
            };
            if same(input, reg(state.result)) || same(input, reg(value.result)) {
                continue;
            }
            let agrees = match number_in(turns.f, w.rows, input) {
                Some(number) => self.note(from, to, number),
                None => match read_from(turns.f, w.rows, input) {
                    Some(phi) => enter(g, w.roles, phi, &mut ways),
                    None => false,
                },
            };
            if !agrees {
                return false;
            }
        }
        true
    }

    /// The states that a turn may set, where the state is the number.
    fn set_from(&self, turns: &Loop, state: Reg, number: u64, runs: &mut Marks) -> u32
        requires { Turns turns.now }
    {
        let g = &turns.analyses.graph;
        let (mut i, end) = (turns.first(), turns.end());
        while i < end {
            runs[g.order[i].id as usize] = false;
            i = turns.after(i);
        }
        runs[turns.head.id as usize] = true;
        i = turns.first();
        while i < end {
            let b = g.order[i];
            if is_entered(turns, b, state, number, runs) {
                runs[b.id as usize] = true;
            }
            i = turns.after(i);
        }
        let mut found = 0;
        for k in 0..self.len {
            if runs[self.from[k % SETTERS].id as usize % BLOCKS] {
                found |= bit(self.sets[k % SETTERS]);
            }
        }
        found
    }

    /// The edges that set the state.
    fn edges_to(&self, state: usize) -> Change {
        let mut c = Change::none(self.to);
        for k in 0..self.len {
            if self.sets[k % SETTERS] == state {
                c.note(self.from[k % SETTERS], self.to, 0);
            }
        }
        c
    }

    /// The states that a run comes to.
    fn reached(&self) -> u32 {
        let mut found = 1;
        for counter in 0..STATES {
            for k in 0..STATES {
                if found & bit(k) != 0 {
                    found |= self.next[k];
                }
            }
        }
        found
    }
}

fn bit(state: usize) -> u32 {
    1 << (state % STATES) as u32
}

/// Where the end leads if it tests the state, which is the number.
pub fn decided(f: &Func, term: &Term, state: Reg, number: u64) -> Option<Label> {
    match *term {
        Term::Branch {
            test: Test::Int {
                cond,
                w,
                lhs,
                rhs: Operand::Imm { bits },
            },
            yes,
            no,
        } if same(lhs, reg(state)) => Some(if eval::compare(cond, w, number, bits) {
            yes
        } else {
            no
        }),
        Term::Switch {
            on,
            cases,
            otherwise,
        } if on.id == state.id && run::within(cases, LISTS) => {
            for k in cases.first..cases.first + cases.len {
                let case = f.cases[k as usize];
                if case.key == number {
                    return Some(case.to);
                }
            }
            match otherwise {
                Otherwise::Goto { to } => Some(to),
                Otherwise::Stuck => None,
            }
        }
        _ => None,
    }
}

/// Whether a block that runs may lead to this one.
fn is_entered(turns: &Loop, b: Label, state: Reg, number: u64, runs: &Marks) -> bool
    requires { Turns turns.now × InOrder turns.now.analyses.now.graph b.id }
{
    let g = &turns.analyses.graph;
    for k in 0..g.npreds(b) {
        let from = g.pred(b, k).id as usize % BLOCKS;
        if runs[from] {
            match decided(turns.f, &turns.f.blocks[from].term, state, number) {
                Some(to) if to.id != b.id => {}
                _ => return true,
            }
        }
    }
    false
}

/// Whether each cycle among the states has one entry: a state with one other before it joins that
/// one, until only the first is left.
fn is_reducible(next: [u32; STATES], reached: u32) -> bool {
    let (mut next, mut left) = (next, reached);
    for counter in 0..STATES {
        for k in 1..STATES {
            let (mut before, mut count) = (0, 0u32);
            for j in 0..STATES {
                if j != k && left & bit(j) != 0 && next[j] & bit(k) != 0 {
                    (before, count) = (j, count.saturating_add(1));
                }
            }
            if left & bit(k) != 0 && count == 1 {
                let joined = before % STATES;
                next[joined] = (next[joined] | next[k]) & !bit(k);
                left &= !bit(k);
            }
        }
    }
    left == 1
}

/// The machine that the phi is the state of, if a run comes to two states or more.
pub fn found(turns: &Loop, w: &StateWriters, state: State, runs: &mut Marks) -> Option<Machine>
    requires { Turns turns.now }
{
    let entry = entry_of(turns)?;
    let start = input_from(turns.f, entry, state.phi)?;
    let mut m = Machine {
        from: [turns.head; SETTERS],
        sets: [0; SETTERS],
        len: 0,
        to: turns.head,
        numbers: [number_in(turns.f, w.rows, start)?; STATES],
        states: 1,
        next: [0; STATES],
    };
    if !m.trace(turns, w, state) || m.states < 2 || m.to.id >= BLOCKS as u32 {
        return None;
    }
    // An edge into a loop inside this one would give that loop a second entry.
    if !turns.analyses.loops.is_in(turns.head, m.to) || !turns.tests(state.result) {
        return None;
    }
    for k in 0..STATES {
        if k < m.states {
            m.next[k] = m.set_from(turns, state.result, m.numbers[k], runs);
        }
    }
    let reached = m.reached();
    if reached.count_ones() >= 2 && is_reducible(m.next, reached) {
        Some(m)
    } else {
        None
    }
}

/// The edges that set a number with which no turn ends again, as the item of a `flatten` over
/// options is taken at once. They are found whatever the loop starts with.
pub fn passing(turns: &Loop, w: &StateWriters, state: State, runs: &mut Marks) -> Option<Change>
    requires { Turns turns.now }
{
    let mut m = Machine {
        from: [turns.head; SETTERS],
        sets: [0; SETTERS],
        len: 0,
        to: turns.head,
        numbers: [0; STATES],
        states: 0,
        next: [0; STATES],
    };
    if !m.trace(turns, w, state) || m.states != 2 || m.to.id != turns.head.id {
        return None;
    }
    if !turns.tests(state.result) {
        return None;
    }
    for k in 0..2 {
        if m.set_from(turns, state.result, m.numbers[k], runs) == bit(1 - k) {
            return Some(m.edges_to(k));
        }
    }
    None
}

/// One state's loop: where an edge that sets the state enters it, where its own such edges lead so
/// far, and the blocks that they leave.
#[derive(Clone, Copy)]
struct Copied {
    entry: Label,
    to: Label,
    from: [Label; SETTERS],
}

fn copied(m: &Machine, twins: &Twins) -> Copied {
    let to = twins.copy[m.to.id as usize % BLOCKS];
    let mut from = m.from;
    for k in 0..SETTERS {
        from[k] = twins.copy[m.from[k].id as usize % BLOCKS];
    }
    Copied {
        entry: to,
        to,
        from,
    }
}

/// An edge that the state rules out leads to `unused`, so that it hands no other number to the state's
/// own loop.
fn lead_on(out: &mut Func, m: &Machine, loops: &[Copied; STATES], unused: Label, state: usize)
    requires { Sized out.old × EndsIn out.old × (state < 5) }
    ensures { Grew out.old out.new }
{
    let own = loops[state];
    for k in 0..m.len {
        let (from, sets) = (own.from[k % SETTERS], m.sets[k % SETTERS] % STATES);
        let to = if m.next[state] & bit(sets) != 0 {
            loops[sets].entry
        } else {
            unused
        };
        if (from.id as usize) < out.nblocks && sets != state {
            redirect(out, from, own.to, to);
        }
    }
}

fn lead_all(out: &mut Func, m: &Machine, loops: &[Copied; STATES], unused: Label)
    requires { Sized out.old × EndsIn out.old }
    ensures { Grew out.old out.new }
{
    let reached = m.reached();
    for k in 0..STATES {
        if reached & bit(k) != 0 {
            lead_on(out, m, loops, unused, k);
        }
    }
}

fn copy_loops(
    turns: &Loop,
    m: &Machine,
    out: &mut Func,
    origins: &mut [Origin],
    twins: &mut Twins,
    loops: &mut [Copied; STATES],
)
    requires { Turns turns.now × Sized out.old × EndsIn out.old × (length origins.old ≡ BLOCKS) }
    ensures { Grew out.old out.new × (length origins.new ≡ BLOCKS) }
{
    let reached = m.reached();
    for k in 1..STATES {
        if reached & bit(k) != 0 {
            turns.copy_turn(out, origins, twins);
            close(turns, out, twins);
            loops[k] = copied(m, twins);
        }
    }
}

/// The loop itself keeps the first state. A turn that comes back to that state partway round ends
/// in a copy of its own, so that the loop is entered at its head alone. Returns whether it copied.
pub fn split(
    turns: &Loop,
    m: &Machine,
    out: &mut Func,
    origins: &mut [Origin],
    twins: &mut Twins,
) -> bool
    requires { Turns turns.now × Sized out.old × EndsIn out.old × (length origins.old ≡ BLOCKS) }
    ensures { Grew out.old out.new × (length origins.new ≡ BLOCKS) }
{
    if !turns.costs_at_most(twins, MAX_COST / STATES as u32) {
        return false;
    }
    let first = Copied {
        entry: m.to,
        to: m.to,
        from: m.from,
    };
    let mut loops = [first; STATES];
    if m.to.id != turns.head.id {
        turns.copy_turn(out, origins, twins);
        loops[0].entry = twins.copy[m.to.id as usize % BLOCKS];
    }
    copy_loops(turns, m, out, origins, twins, &mut loops);
    // No run comes to this copy, and it goes once the walks have decided the tests.
    turns.copy_turn(out, origins, twins);
    close(turns, out, twins);
    lead_all(out, m, &loops, twins.copy[m.to.id as usize % BLOCKS]);
    true
}
