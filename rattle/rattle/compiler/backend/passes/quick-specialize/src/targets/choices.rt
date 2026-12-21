// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finds the bought instances that aren't whole, and an order in which to give them targets.

ghost { from Rattle.specializer.specs.Internal.Ids use AreCalls, HeadCalls };
ghost { from Rattle.specializer.specs.Internal.Terms.Ids use AreBelow };

use crate::graph::RecordId;
use crate::table::{NONE, Table};
use crate::terms::TermId;

#[derive(Clone, Copy)]
struct Choice {
    /// The instance isn't whole, and has no target yet.
    is_undecided: bool,
    /// The latest of its calls from bought instances, in `calls`, or `NONE`.
    calls: u32,
    /// How many of its callees aren't whole, and have no target yet.
    waits_for: u32,
}

const UNBOUGHT: Choice = Choice {
    is_undecided: false,
    calls: NONE,
    waits_for: 0,
};

#[derive(Clone, Copy)]
struct Call {
    caller: RecordId,
    callee: RecordId,
    /// The call of the same instance before this one, or `NONE`.
    earlier: u32,
}

#[derive(Drop)]
pub struct Choices {
    /// One for each record that there was at the start.
    choices: Table<Choice>,
    calls: Table<Call>,
    pending: Table<RecordId>,
    /// The instances that aren't whole.
    pub partial: Table<RecordId>,
    pub name: Table<TermId>,
    /// The private copies whose calls have no targets yet.
    pub copies: Table<RecordId>,
    ghost has_calls: { AreCalls calls (length choices) },
    ghost has_heads: { HeadCalls choices calls },
    ghost has_pending: { AreBelow pending (length choices) },
    ghost has_partial: { AreBelow partial (length choices) },
}

impl Choices {
    ghost { from RattleLemmas.Options use IfSome };
    ghost { from native.List use get_elem? as slice_get };

    #[never_panics]
    pub fn new() -> Self {
        Choices {
            choices: Table::new(),
            calls: Table::new(),
            pending: Table::new(),
            partial: Table::new(),
            name: Table::new(),
            copies: Table::new(),
        }
    }

    /// Forgets the latest choices, and makes room for this many records.
    #[never_panics]
    pub fn start(&mut self, count: u32)
        ensures { length self.new.choices ≡ count }
    {
        self.forget_calls();
        self.pending.clear();
        self.partial.clear();
        self.choices.resize(count, UNBOUGHT);
    }

    /// Once each instance is decided, only the ends of calls have anything to forget.
    #[never_panics]
    fn forget_calls(&mut self)
        ensures { self.new.calls ≡ [] }
    {
        while let Some(call) = self.calls.pop() {
            self.choices.put(call.caller, UNBOUGHT);
            self.choices.put(call.callee, UNBOUGHT);
        }
    }

    #[never_panics]
    pub fn note_call(&mut self, caller: RecordId, callee: RecordId, is_bought: bool)
        requires { (caller < length self.old.choices) × (callee < length self.old.choices) }
        ensures { length self.new.choices ≡ length self.old.choices }
    {
        if !is_bought {
            self.add_pending(caller);
            return;
        }
        let choice = self.choices.item(callee);
        let calls = self.calls.push(Call {
            caller,
            callee,
            earlier: choice.calls,
        });
        self.choices.put(callee, Choice { calls, ..choice });
    }

    /// Starts from those that call something that isn't bought.
    #[never_panics]
    pub fn find_partial(&mut self)
        ensures { length self.new.choices ≡ length self.old.choices }
    {
        while let Some(id) = self.next_pending() {
            if !self.choices.item(id).is_undecided {
                self.partial.push(id);
                self.decide(id, true);
            }
        }
    }

    /// It waits for good, and so do its callers.
    #[never_panics]
    pub fn hold(&mut self, id: RecordId)
        requires { id < length self.old.choices }
        ensures choices { length self.new.choices ≡ length self.old.choices }
        ensures partial { self.new.partial ≡ self.old.partial }
    {
        self.count_wait(id, true);
    }

    /// Those that wait for nothing become pending.
    #[never_panics]
    pub fn find_ready(&mut self)
        ensures { length self.new.choices ≡ length self.old.choices }
    {
        self.pending.clear();
        for index in 0..self.partial.len() {
            let id = self.partial.item(index);
            if self.choices.item(id).waits_for == 0 {
                self.add_pending(id);
            }
        }
    }

    #[never_panics]
    fn add_pending(&mut self, id: RecordId)
        requires { id < length self.old.choices }
        ensures choices { self.new.choices ≡ self.old.choices }
        ensures calls { self.new.calls ≡ self.old.calls }
        ensures partial { self.new.partial ≡ self.old.partial }
    {
        self.pending.push(id);
    }

    #[never_panics]
    pub fn next_pending(&mut self) -> Option<RecordId>
        ensures choices { self.new.choices ≡ self.old.choices }
        ensures is_record { IfSome result λ id. id < length self.old.choices }
    {
        self.pending.pop()
    }

    /// The callers that this affects become pending.
    #[never_panics]
    pub fn decide(&mut self, id: RecordId, is_undecided: bool)
        requires { id < length self.old.choices }
        ensures { length self.new.choices ≡ length self.old.choices }
    {
        let own = self.choices.item(id);
        self.update(
            id,
            Choice {
                is_undecided,
                ..own
            },
        );
        let mut next = own.calls;
        while next != NONE {
            let call = self.calls.item(next);
            self.count_wait(call.caller, is_undecided);
            next = call.earlier;
        }
    }

    /// The instance keeps its calls.
    #[never_panics]
    fn update(&mut self, id: RecordId, choice: Choice)
        requires {
            (was : _) × (slice_get self.old.choices id ≡ Some was) × (choice.calls ≡ was.calls)
        }
        ensures choices { length self.new.choices ≡ length self.old.choices }
        ensures calls { self.new.calls ≡ self.old.calls }
        ensures partial { self.new.partial ≡ self.old.partial }
        ensures copies { self.new.copies ≡ self.old.copies }
    {
        self.choices.put(id, choice);
    }

    #[never_panics]
    fn count_wait(&mut self, caller: RecordId, is_undecided: bool)
        requires { caller < length self.old.choices }
        ensures choices { length self.new.choices ≡ length self.old.choices }
        ensures calls { self.new.calls ≡ self.old.calls }
        ensures partial { self.new.partial ≡ self.old.partial }
    {
        let choice = self.choices.item(caller);
        let waits_for = if is_undecided {
            choice.waits_for.wrapping_add(1)
        } else {
            choice.waits_for.wrapping_sub(1)
        };
        self.update(
            caller,
            Choice {
                waits_for,
                ..choice
            },
        );
        if is_undecided || waits_for == 0 {
            self.add_pending(caller);
        }
    }

    /// The instance at this place in `partial`, if it has no target yet. It counts as decided now.
    #[never_panics]
    pub fn take_undecided(&mut self, index: u32) -> Option<RecordId>
        requires { index < length self.old.partial }
        ensures choices { length self.new.choices ≡ length self.old.choices }
        ensures partial { self.new.partial ≡ self.old.partial }
        ensures copies { self.new.copies ≡ self.old.copies }
        ensures is_record { IfSome result λ id. id < length self.old.choices }
    {
        let id = self.partial.item(index);
        let choice = self.choices.item(id);
        if !choice.is_undecided {
            return None;
        }
        let (is_undecided, waits_for) = (false, 0);
        self.update(
            id,
            Choice {
                is_undecided,
                waits_for,
                ..choice
            },
        );
        Some(id)
    }
}
