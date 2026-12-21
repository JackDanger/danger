// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The verdicts so far.

ghost { from Rattle.held.specs.Verdicts use AllSuit, Suits };
ghost { from RattleLemmas.Options use IfSome };

use crate::rules::Verdict;
use base::ItemId;
use std::collections::HashMap;

/// A hidden type, a marker, and how many arguments the type has.
pub(crate) type Key = (ItemId, ItemId, usize);

#[derive(Drop)]
pub(crate) struct Verdicts {
    all: HashMap<Key, Verdict>,
    ghost suit: { AllSuit all },
}

impl Verdicts {
    pub fn new() -> Self {
        Verdicts {
            all: HashMap::new(),
        }
    }

    pub fn get(&self, key: Key) -> Option<&Verdict>
        ensures { IfSome result λ it. Suits (key, it.now) }
    {
        self.all.get(&key)
    }

    pub fn insert(&mut self, key: Key, verdict: Verdict)
        requires { Suits (key, verdict) }
    {
        self.all.insert(key, verdict);
    }
}
