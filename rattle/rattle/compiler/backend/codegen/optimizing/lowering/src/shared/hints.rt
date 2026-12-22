// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What `borrows` has found, in the order in which the pass asks for it.

use mir::Local;
use o3_homes::Spot;

/// About one parameter or statement.
#[derive(Clone, Copy)]
pub struct Hint {
    /// The local that it defines borrows.
    pub(super) borrows: bool,
    /// What it borrows is the result's place.
    pub(super) is_result: bool,
    /// For a definition, the position of the last read. For a compound statement, the one after it.
    pub(super) until: usize,
}

pub const NO_HINT: Hint = Hint {
    borrows: false,
    is_result: false,
    until: 0,
};

#[derive(Drop)]
pub struct Hints {
    all: Vec<Hint>,
    next: usize,
    /// Of each local's definition that the pass lowered last.
    last_reads: Vec<usize>,
    /// The locals that are to keep their values in shared homes where paths meet, next last.
    lasting: Vec<Vec<Local>>,
    /// The locals to build where the next statement stores them, in order.
    relays: Vec<Local>,
}

impl Hints {
    pub fn new(all: Vec<Hint>, locals: usize) -> Hints
        ensures {
            (result.all ≡ all) × (result.next ≡ 0) × (length result.last_reads ≡ locals)
        }
    {
        let mut last_reads = Vec::new();
        for _local in 0..locals {
            last_reads.push(usize::MAX);
        }
        Hints {
            all,
            next: 0,
            last_reads,
            lasting: Vec::new(),
            relays: Vec::new(),
        }
    }

    /// For a function that isn't generic.
    pub fn of_spots(lasting: Vec<Vec<Local>>, spots: &[Spot]) -> Hints
        requires { length spots.now < 2 ^ 32 }
    {
        let mut relays = Vec::new();
        for local in 0..u32::try_from(spots.len()).unwrap() {
            if let Spot::Relay = spots[local as usize] {
                relays.push(local);
            }
        }
        Hints {
            all: Vec::new(),
            next: 0,
            last_reads: Vec::new(),
            lasting,
            relays,
        }
    }

    pub fn is_relay(&self, local: Local) -> bool {
        self.relays.binary_search(&local).is_ok()
    }

    pub fn take_lasting(&mut self) -> Vec<Local>
        ensures { self.new ≡ record self.old { lasting = self.new.lasting } }
    {
        match self.lasting.pop() {
            Some(locals) => locals,
            None => Vec::new(),
        }
    }

    pub fn take(&mut self) -> Hint
        requires { self.old.next < length self.old.all }
        ensures { self.new ≡ record self.old { next = self.old.next + 1 } }
    {
        let hint = self.all[self.next];
        self.next += 1;
        hint
    }

    pub fn begin_definition(&mut self, local: Local, hint: Hint)
        requires { local < length self.old.last_reads }
        ensures same { self.new ≡ record self.old { last_reads = self.new.last_reads } }
        ensures count { length self.new.last_reads ≡ length self.old.last_reads }
    {
        self.last_reads[local as usize] = hint.until;
    }

    pub fn is_read_after(&self, local: Local, compound: Hint) -> bool
        requires { local < length self.now.last_reads }
    {
        self.last_reads[local as usize] >= compound.until
    }
}
