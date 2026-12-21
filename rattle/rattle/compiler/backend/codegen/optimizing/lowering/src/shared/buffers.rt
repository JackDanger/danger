// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The locals of open types that have a buffer.

ghost { from Rattle.limits.specs.TheConstants use MAX_SHARED_BUFFERS };
ghost {
  from Rattle.to_mid.specs.Internal.Shared.Buffers use AreDifferent, AreOpenAt, IsOpenAt, count_open
};
ghost { from RattleLemmas.Options use IfSome, IsNone };
ghost { from RattleTables.Table use IsIn };
ghost { from native.List use get_elem? as get_elem__, get_or };
ghost { from std.Option use some };

use limits::MAX_SHARED_BUFFERS;
use mir::{Local, TermIndex};

#[derive(Drop)]
pub struct Buffers {
    /// For each local, the term of its type if that is open.
    open_terms: Vec<Option<TermIndex>>,
    /// The locals that have buffers, and their types.
    pub owners: Vec<Local>,
    pub terms: Vec<TermIndex>,
    pub ghost differ: { AreDifferent owners },
    pub ghost are_open: { AreOpenAt open_terms owners terms },
    pub ghost are_few: { count_open open_terms ≤ MAX_SHARED_BUFFERS },
}

impl Buffers {
    ghost { from Rattle.to_mid.specs.Internal.Shared.Frames use Extends };

    /// Nothing, if too many locals may need a buffer.
    pub fn new(open_terms: Vec<Option<TermIndex>>) -> Option<Buffers>
        ensures { IfSome result λ it. it.open_terms ≡ open_terms }
    {
        if count_open(&open_terms) > MAX_SHARED_BUFFERS {
            return None;
        }
        Some(Buffers {
            open_terms,
            owners: Vec::new(),
            terms: Vec::new(),
        })
    }

    pub fn none() -> Buffers {
        Buffers {
            open_terms: Vec::new(),
            owners: Vec::new(),
            terms: Vec::new(),
        }
    }

    pub fn open_term(&self, local: Local) -> Option<TermIndex>
        requires { local < length self.now.open_terms }
        ensures { get_or self.now.open_terms local None ≡ result }
    {
        self.open_terms[local as usize]
    }

    /// The position of the local's buffer, which is new the first time.
    pub fn take(&mut self, local: Local, term: TermIndex) -> usize
        requires { IsOpenAt self.old.open_terms local term }
        ensures found { get_elem__ self.new.owners result ≡ some local }
        ensures small { result ≤ MAX_SHARED_BUFFERS }
        ensures grows { Extends self.old self.new }
        ensures keeps { self.new.open_terms ≡ self.old.open_terms }
    {
        if let Some(position) = position_of(&self.owners, local) {
            return position;
        }

        let position = self.owners.len();
        self.owners.push(local);
        self.terms.push(term);
        position
    }
}

fn count_open(open_terms: &[Option<TermIndex>]) -> usize
    ensures { result ≡ count_open open_terms.now }
{
    let mut count = 0;
    let mut first = open_terms.len();
    while first > 0 {
        first -= 1;
        if open_terms[first].is_some() {
            count += 1;
        }
    }
    count
}

fn position_of(owners: &[Local], local: Local) -> Option<usize>
    ensures found { IfSome result λ position. get_elem__ owners.now position ≡ some local }
    ensures missing { IsNone result → ¬ (IsIn local owners.now) }
{
    for position in 0..owners.len() {
        if owners[position] == local {
            return Some(position);
        }
    }
    None
}
