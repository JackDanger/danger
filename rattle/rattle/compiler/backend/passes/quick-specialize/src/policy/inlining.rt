// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What it costs to inline a finished function, and which calls do so.

ghost { from Rattle.specializer.specs.Internal.Results use IsIndexed };
ghost { from Rattle.specializer.specs.Internal.Tables use tables_of };
ghost { use Rattle.specializer.specs.Internal.Terms.Steps as OfTerms };
ghost { from Rattle.specializer.specs.Internal.Terms.Table use IsTable };
ghost {
  from Rattle.specializer.specs.Internal.Walking use CallsRecord, HoldsOfRows, IsMeasured, MayInline
};
ghost { from Rattle.specializer.types use code-Op as Kind };
ghost { from Rattle.specializer_rules.specs.Moves use HasArms };
ghost { from RattleLanguage.Types use Declarations };
ghost { from RattleLemmas.Options use IfSome };

use crate::builder::Builder;
use crate::code::{Code, Instruction, Op, READS_LIST, Store};
use crate::graph::{self, Graph, RecordId};
use crate::library::Hint;
use crate::policy::vectors::is_rare_work;
use crate::policy::{LISTED_PER_INSTRUCTION, Site, is_black_box};
use crate::table::NONE;
use crate::terms::{SCALAR_COUNT, Terms, fields};
use crate::walk::Walker;
use mir::Statement;

/// A value of up to this many words is paid for by the statements that use it.
const FREE_WORDS: u32 = 12;

/// Past that, this many words of a frame count as a statement.
const WORDS_PER_STATEMENT: u32 = 4;

/// What a function's callers need to know to inline it, as in its plan.
#[derive(Clone, Copy)]
pub(crate) struct Cost {
    pub size: u32,
    pub whole_size: u32,
}

pub(crate) const NEVER: Cost = Cost {
    size: NONE,
    whole_size: NONE,
};

/// Inlining a function adds its stack memory to each frame of its caller. Large values take turns
/// in a frame, so only the largest counts. Building the result doesn't, as a call needs room for that too.
#[never_panics]
pub(crate) fn cost_of(b: &mut Builder<'_>, g: &Graph<'_>, code: &Code, is_in_cycle: bool) -> Cost
    requires inside {
        code.now.instructions.start + code.now.instructions.len ≤ length b.old.store.instructions
    }
    requires measured { HoldsOfRows b.old.store.instructions code.now (IsMeasured b.old.terms) }
    requires arms {
        HoldsOfRows b.old.store.instructions code.now
          λ it. it.op ≡ Kind.Switch → HasArms (tables_of b.old.store) it.c it.b
    }
    requires leaves {
        HoldsOfRows b.old.store.instructions code.now
          λ it. it.op ≡ Kind.Other → it.c < length b.old.store.others
    }
    requires calls {
        HoldsOfRows b.old.store.instructions code.now
          (CallsRecord b.old.terms (length g.now.records))
    }
    requires table { (declarations : Declarations) × IsTable declarations b.old.terms }
    ensures store { b.new.store ≡ b.old.store }
    ensures steps { OfTerms.Steps b.old.terms b.new.terms λ _. ⊤ }
{
    // Addresses and variables count for little, but not for nothing.
    let mut cost = code.size.max(code.instructions.len / 4);
    if is_in_cycle || cost > g.policy.favored_size {
        return NEVER;
    }
    let (mut stored, mut largest, mut calls, mut latest) = (0u32, 0u32, 0u32, 0u32);
    for position in code.instructions.start..b.store.instructions.end_of(code.instructions) {
        let it = b.store.instructions.item(position);
        if latest != 0 {
            // A call that doesn't return is free.
            if !matches!(it.op, Op::Unreachable) {
                calls = calls.saturating_add(latest);
            }
            latest = 0;
        }

        match it.op {
            Op::Storage => {
                stored = stored.saturating_add(large_words(&mut b.terms, it));
                continue;
            }
            Op::Switch => {
                cost = cost.saturating_add(b.store.listed_by(it) / LISTED_PER_INSTRUCTION);
                continue;
            }
            Op::Other if is_rare_work(&b.store, it) || is_black_box(&b.store, it) => return NEVER,
            Op::Other | Op::Call => latest = cost_of_call(&b.store, &b.terms, g, it),
            _ => {}
        }

        if it.has(READS_LIST) {
            cost = cost.saturating_add(it.b / LISTED_PER_INSTRUCTION);
        }
        if it.ty < SCALAR_COUNT || matches!(it.op, Op::Construct) && it.ty == code.result {
            continue;
        }
        largest = largest.max(large_words(&mut b.terms, it));
    }
    let size = cost.saturating_add(stored.saturating_add(largest) / WORDS_PER_STATEMENT);
    Cost {
        size,
        whole_size: size.saturating_add(calls).saturating_add(latest),
    }
}

/// The callee's whole cost, or 0 if this is no call.
#[never_panics]
fn cost_of_call(store: &Store<'_>, terms: &Terms<'_>, g: &Graph<'_>, it: Instruction) -> u32
    requires leaf { it.op ≡ Kind.Other → it.c < length store.now.others }
    requires call { CallsRecord terms.now (length g.now.records) it }
{
    if let Op::Other = it.op {
        let mut statements = store.others[it.c as usize].statement.clone();
        let is_call = matches!(statements.next(), Some(Statement::Call(..)));
        return if is_call { NONE } else { 0 };
    }
    if !matches!(it.op, Op::Call) {
        return 0;
    }
    g.plan(terms.known(it.c).memo).whole_cost
}

#[never_panics]
fn large_words(terms: &mut Terms<'_>, it: Instruction) -> u32
    requires measured { IsMeasured terms.old it }
    requires table { (declarations : Declarations) × IsTable declarations terms.old }
    ensures steps { OfTerms.Steps terms.old terms.new λ _. ⊤ }
    ensures more { length terms.old.nodes ≤ length terms.new.nodes }
{
    let ty = match it.op {
        Op::Storage => it.c,
        Op::Nothing
        | Op::Parameter
        | Op::Literal
        | Op::Set
        | Op::Field
        | Op::Element
        | Op::Further
        | Op::Store
        | Op::EndStorage
        | Op::Block
        | Op::EndBlock
        | Op::Loop
        | Op::EndLoop
        | Op::Switch
        | Op::Case
        | Op::EndSwitch
        | Op::Exit
        | Op::Return
        | Op::Abort(_)
        | Op::Unreachable => return 0,
        _ => it.ty,
    };
    if ty < SCALAR_COUNT {
        return 0;
    }
    fields::bound(terms, ty).words.saturating_sub(FREE_WORDS)
}

#[inline]
#[never_panics]
pub(crate) fn inlinable(
    terms: &Terms<'_>,
    g: &Graph<'_>,
    w: &Walker,
    id: RecordId,
    is_decided: bool,
    is_in_loop: bool,
) -> Option<Code>
    requires { (id < length g.now.records) × IsIndexed terms.now g.now }
    ensures { IfSome result (MayInline g.now w.now id) }
{
    let (record, plan) = (g.records.item(id), g.plan(id));
    // A call from outside a cycle only begins its turns, so inlining it saves little.
    let is_outside = (plan.cycle != NONE) & (plan.cycle != w.cycle);
    if plan.cost == NONE || is_outside || record.code == NONE {
        return None;
    }
    let template = graph::template_of(terms, g, id);
    let code = g.codes.item(record.code);
    let site = Site {
        is_in_loop,
        helps: w.helps,
    };
    // The library's own code for it is at least as good, and its callees are inlined there. But a
    // helper is likely to be called in a loop, and one that insists may be twice as large.
    let insists = matches!(template.hint, Hint::Always);
    let largest = if template.is_below & !is_in_loop & !w.is_below & !w.helps {
        g.policy.tiny_size.saturating_mul(if insists { 2 } else { 1 })
    } else {
        g.policy.largest_inlined(template, plan, &code, site)
    };
    // Only one arm is copied then.
    let is_small = (plan.cost <= largest) | is_decided;
    let suits = is_small & !((w.sleeps | code.sleeps) & (w.asks | code.asks));
    if suits { Some(code) } else { None }
}

#[inline]
#[never_panics]
pub(crate) fn room_left(g: &Graph<'_>, room: u32, id: RecordId, is_decided: bool) -> Option<u32>
    requires { id < length g.now.records }
{
    if is_decided {
        return room.checked_sub(g.policy.tiny_size);
    }
    let cost = g.plan(id).cost;
    if cost > g.policy.tiny_size {
        return room.checked_sub(cost);
    }
    Some(room)
}
