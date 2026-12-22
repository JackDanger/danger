// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The steps that drop dead code, merge stores and tests, and tidy the graph.

ghost { from Rattle.mid_flow.specs.Same use SameEdges };
ghost { from Rattle.simplify.specs.Kept use Good, Kept as Kept_ };
ghost { from Rattle.simplify.specs.Bounds.Lent use Fresh, Ready as Ready_, ScratchSized, Stepped };
ghost { from Rattle.simplify.specs.View use Analyzed };

use crate::blocks::in_order;
use crate::branches::{entries, spans};
use crate::cleanup::loose::sent;
use crate::cleanup::{blank, dead, forgotten, loose, overwritten, stores, tidy};
use crate::steps::keep::{is_ssa, keep_if_copied, keep_if_reshaped};
use crate::steps::reshaping::{insert_exits, part_returns};
use crate::steps::{ladders, start_copy};
use crate::unroll::peel::Loop;
use crate::walk::state::Stage;
use crate::{Effort, Scratch};
use mid::Func;

/// Joins tests. No later walk proposes copies, until a round opens again.
pub fn end_walks(f: &mut Func, s: &mut Scratch)
    requires { Good f.old × ScratchSized s.old × Fresh f.old s.old }
    ensures {
        Kept_ f.old f.new
        × ScratchSized s.new
        × Fresh f.new s.new
        × (Analyzed s.old.analyses f.old → Analyzed s.new.analyses f.new)
    }
{
    s.walk.threading.is_wanted = false;
    join_spans(f, s);
}

fn join_spans(f: &mut Func, s: &mut Scratch)
    requires { Good f.old × ScratchSized s.old × Fresh f.old s.old }
    ensures {
        Kept_ f.old f.new
        × ScratchSized s.new
        × Fresh f.new s.new
        × (Analyzed s.old.analyses f.old → Analyzed s.new.analyses f.new)
    }
{
    if !s.stopped && spans::join_all(f, &s.analyses.graph, &mut s.roles) {
        s.analyses.update(f);
    }
}

pub fn merge_stores(f: &mut Func, s: &mut Scratch)
    requires { Good f.old × ScratchSized s.old }
    ensures value {
        Kept_ f.old f.new
        × ScratchSized s.new
        × (s.new.analyses ≡ s.old.analyses)
        × SameEdges f.old f.new
    }
    ensures spent { s.old.stopped ≡ true → s.new.stopped ≡ true }
{
    if !s.stopped && stores::may_merge(f) && is_ssa(f, s) {
        stores::merge(f, &s.analyses, &mut s.roles, &mut s.stores);
    }
}

pub fn drop_overwritten(f: &mut Func, s: &mut Scratch)
    requires { Good f.old × ScratchSized s.old }
    ensures { Kept_ f.old f.new × ScratchSized s.new × (Fresh f.old s.old → Fresh f.new s.new) }
{
    if !s.stopped {
        overwritten::sweep(f, &mut s.blank);
    }
}

/// A store of a word that may hold anything makes earlier stores dead, and then goes itself unless
/// it may do so for more.
fn clear_blanks(f: &mut Func, s: &mut Scratch, spares_inner: bool)
    requires { Good f.old × ScratchSized s.old }
    ensures {
        Kept_ f.old f.new
        × ScratchSized s.new
        × (s.new.analyses ≡ s.old.analyses)
        × SameEdges f.old f.new
    }
{
    if blank::has_any(f) {
        if forgotten::was_swept(f, &mut s.forgotten) && s.keeps_blanks && spares_inner {
            return;
        }
        blank::wait_for_none(f, &mut s.blank);
        let waits = &mut s.blank.waits;
        forgotten::sweep(f, &s.analyses, &mut s.forgotten, waits, s.keeps_blanks);
        if !spares_inner {
            forgotten::release_inner(f, &s.analyses, &mut s.forgotten, waits);
        }
        blank::fill(f, &mut s.blank);
    }
}

fn sweep(f: &mut Func, s: &mut Scratch, stage: Stage, spares_inner: bool)
    requires { Good f.old × ScratchSized s.old }
    ensures {
        Kept_ f.old f.new
        × ScratchSized s.new
        × (s.new.analyses ≡ s.old.analyses)
        × SameEdges f.old f.new
    }
{
    if !s.stopped {
        clear_blanks(f, s, spares_inner);
        dead::sweep(f, &s.roles, &s.analyses.loops, &mut s.dead, stage);
    }
}

pub fn sweep_dead(f: &mut Func, s: &mut Scratch, stage: Stage)
    requires { Good f.old × ScratchSized s.old }
    ensures {
        Kept_ f.old f.new
        × ScratchSized s.new
        × (s.new.analyses ≡ s.old.analyses)
        × SameEdges f.old f.new
    }
{
    sweep(f, s, stage, true);
}

/// As `sweep_dead`, and drops the waiting stores of innermost loops without a copy, where they
/// would count against versions and unrolling.
pub fn sweep_inner(f: &mut Func, s: &mut Scratch)
    requires { Good f.old × ScratchSized s.old }
    ensures {
        Kept_ f.old f.new
        × ScratchSized s.new
        × (s.new.analyses ≡ s.old.analyses)
        × SameEdges f.old f.new
    }
{
    sweep(f, s, Stage::Early, false);
}

/// No such store waits any longer. Selection drops unread lines, but no division, so a store of a
/// quotient that is written again goes before the sweep.
pub fn sweep_last(f: &mut Func, s: &mut Scratch)
    requires { Good f.old × ScratchSized s.old }
    ensures {
        Kept_ f.old f.new
        × ScratchSized s.new
        × (s.new.analyses ≡ s.old.analyses)
        × SameEdges f.old f.new
    }
{
    s.keeps_blanks = false;
    if dead::divides(f) {
        overwritten::sweep(f, &mut s.blank);
    }
    sweep_dead(f, s, Stage::Last);
}

/// For a function that no sweep is to follow.
pub fn drop_blanks(f: &mut Func, s: &mut Scratch)
    requires { Good f.old × ScratchSized s.old }
    ensures { Kept_ f.old f.new × ScratchSized s.new }
{
    if blank::has_any(f) {
        blank::wait_for_none(f, &mut s.blank);
        blank::fill(f, &mut s.blank);
    }
    sent::fill(f);
}

/// Comes after the steps that join floats into vectors, and before lines move down to their readers.
pub fn free_upper_halves(f: &mut Func, spare: &mut Func, s: &mut Scratch)
    requires { Ready_ f.old spare.old s.old × Analyzed s.old.analyses f.old }
    ensures { Stepped f.old f.new spare.new s.new × Analyzed s.new.analyses f.new }
{
    if !s.stopped {
        loose::loosen(f, spare, &mut s.loose);
    }
    sent::fill(f);
}

pub fn tidy_graph(f: &mut Func, spare: &mut Func, s: &mut Scratch)
    requires { Ready_ f.old spare.old s.old }
    ensures { Stepped f.old f.new spare.new s.new × Fresh f.new s.new }
{
    if !s.stopped {
        tidy::tidy(f, spare, &mut s.analyses.graph, &mut s.tidy, &mut s.origins);
        keep_if_copied(f, spare, s);
        s.analyses.update(f);
    }
}

/// The tidying that opens a round. Once a walk has folded addresses, stores that are written again
/// go, and the next walk may find that the last one puts back what lay there before.
pub fn tidy_round(f: &mut Func, spare: &mut Func, s: &mut Scratch, rounds: u32)
    requires { Ready_ f.old spare.old s.old }
    ensures { Stepped f.old f.new spare.new s.new × Fresh f.new s.new }
{
    tidy_graph(f, spare, s);
    if rounds > 0 {
        drop_overwritten(f, s);
    } else {
        part_entries(f, spare, s);
    }
}

/// How many cycles get one head, and how many times its size the function may reach by it.
const MAX_CYCLES: u32 = 24;

const MAX_GROWTH: usize = 4;

/// Returns whether it wrote a copy, which its check may refuse.
fn part_once(f: &mut Func, spare: &mut Func, s: &mut Scratch) -> bool
    requires { Ready_ f.old spare.old s.old × Analyzed s.old.analyses f.old }
    ensures { Stepped f.old f.new spare.new s.new × Fresh f.new s.new }
{
    let Some(head) = entries::shared_head(f, &s.analyses) else {
        return false;
    };
    if !in_order(&s.analyses.graph, head) {
        return false;
    }
    start_copy(f, spare, s);
    let analyses = &s.analyses;
    let turns = Loop { f, analyses, head };
    if !entries::part(&turns, spare, &mut s.origins, &mut s.twins) {
        return false;
    }
    keep_if_reshaped(f, spare, s);
    tidy_graph(f, spare, s);
    true
}

fn part_entries(f: &mut Func, spare: &mut Func, s: &mut Scratch)
    requires { Ready_ f.old spare.old s.old × Fresh f.old s.old }
    ensures { Stepped f.old f.new spare.new s.new × Fresh f.new s.new }
{
    let most = MAX_GROWTH * (f.ninsts + f.nblocks);
    for counter in 0..MAX_CYCLES {
        if s.stopped || f.ninsts + f.nblocks > most {
            return;
        }
        if !part_once(f, spare, s) {
            return;
        }
    }
}

/// What is still safe once the pass has stopped: these steps read no table that another wrote.
pub fn tidy_if_stopped(f: &mut Func, spare: &mut Func, s: &mut Scratch, effort: Effort)
    requires { Ready_ f.old spare.old s.old }
    ensures { Stepped f.old f.new spare.new s.new }
{
    if s.stopped {
        s.stopped = false;
        tidy_and_drop(f, spare, s, effort.parts_exits);
    }
    if s.keeps_blanks & !s.found_tables {
        drop_blanks(f, s);
    }
}

/// Stores are compared within a block, so blocks are joined first. The exits come after the last
/// tidying, which would drop them.
pub fn tidy_and_drop(f: &mut Func, spare: &mut Func, s: &mut Scratch, parts_exits: bool)
    requires { Ready_ f.old spare.old s.old }
    ensures { Stepped f.old f.new spare.new s.new }
{
    tidy_graph(f, spare, s);
    ladders::join_late(f, spare, s);
    part_returns(f, spare, s);
    insert_exits(f, spare, s, parts_exits);
    drop_overwritten(f, s);
}
