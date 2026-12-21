// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Whether one term is another with some of its parts cut out.
//!
//! An endless list of terms with finitely many heads has a term that is embedded in a later one. So
//! a search that stops at such pairs ends, and one among unrelated types goes on.

ghost {
  from Rattle.mir_optimizer.specs.Steps.Embedding use
    Answers, AreAwaited, Decides, Embeds, HasInside, IsRightFor, Matches
};
ghost { from Rattle.mir_optimizer.specs.Terms use count_of };
ghost { from RattleLemmas.Results use IfErr };

use super::{TermId, Terms};
use crate::table::Table;
use std::collections::HashMap;

#[derive(Drop)]
pub struct Embeddings<'x, 'a> {
    terms: &'x Terms<'a>,
    /// The answer for each pair that has been decided.
    decided: HashMap<u64, bool>,
}

/// The error is a pair that has to be decided first.
type Answer = Result<bool, (TermId, TermId)>;

impl<'x, 'a> Embeddings<'x, 'a> {
    pub fn new(terms: &'x Terms<'a>) -> Self
        ensures { IsRightFor terms.now result }
    {
        Embeddings {
            terms,
            decided: HashMap::new(),
        }
    }

    pub fn is_embedded(&mut self, inner: TermId, outer: TermId) -> bool
        requires right { IsRightFor self.old.terms.now self.old }
        requires inner { inner < count_of self.old.terms.now }
        requires outer { outer < count_of self.old.terms.now }
        ensures decides { Decides result (Embeds self.old.terms.now inner outer) }
        ensures right { IsRightFor self.old.terms.now self.new }
    {
        match self.recall(inner, outer) {
            Ok(holds) => holds,
            Err(_) => self.search(inner, outer),
        }
    }

    fn search(&mut self, inner: TermId, outer: TermId) -> bool
        requires right { IsRightFor self.old.terms.now self.old }
        requires pair { AreAwaited self.old.terms.now (inner, outer) }
        ensures decides { Decides result (Embeds self.old.terms.now inner outer) }
        ensures right { IsRightFor self.old.terms.now self.new }
    {
        let (mut pair, mut waiting) = ((inner, outer), Table::new());
        'pairs: loop {
            match self.decide(pair.0, pair.1) {
                Err(needed) => {
                    waiting.push(pair);
                    pair = needed;
                }
                Ok(holds) => {
                    self.decided.insert(key(pair.0, pair.1), holds);
                    let Some(earlier) = waiting.pop() else {
                        return holds;
                    };
                    pair = earlier;
                }
            }
        }
    }

    fn decide(&self, inner: TermId, outer: TermId) -> Answer
        requires right { IsRightFor self.now.terms.now self.now }
        requires pair { AreAwaited self.now.terms.now (inner, outer) }
        ensures { Answers self.now.terms.now result (Embeds self.now.terms.now inner outer) }
    {
        if self.match_arguments(inner, outer)? {
            return Ok(true);
        }
        self.find_inside(inner, outer)
    }

    fn match_arguments(&self, inner: TermId, outer: TermId) -> Answer
        requires right { IsRightFor self.now.terms.now self.now }
        requires pair { AreAwaited self.now.terms.now (inner, outer) }
        ensures { Answers self.now.terms.now result (Matches self.now.terms.now inner outer) }
    {
        let (own, other) = (self.terms.node(inner), self.terms.node(outer));
        let count = own.arguments.len();
        if own.head != other.head || count != other.arguments.len() {
            return Ok(false);
        }
        for index in 0..count {
            if !self.recall(own.arguments[index], other.arguments[index])? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn find_inside(&self, inner: TermId, outer: TermId) -> Answer
        requires right { IsRightFor self.now.terms.now self.now }
        requires pair { AreAwaited self.now.terms.now (inner, outer) }
        ensures { Answers self.now.terms.now result (HasInside self.now.terms.now inner outer) }
    {
        let arguments = &self.terms.node(outer).arguments;
        for index in 0..arguments.len() {
            if self.recall(inner, arguments[index])? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn recall(&self, inner: TermId, outer: TermId) -> Answer
        requires right { IsRightFor self.now.terms.now self.now }
        requires inner { inner < count_of self.now.terms.now }
        requires outer { outer < count_of self.now.terms.now }
        ensures answers {
            Answers self.now.terms.now result (Embeds self.now.terms.now inner outer)
        }
        ensures differ { IfErr result λ _. ¬ (inner ≡ outer) }
    {
        if inner == outer {
            return Ok(true);
        }
        match self.decided.get(&key(inner, outer)) {
            Some(holds) => Ok(*holds),
            None => Err((inner, outer)),
        }
    }
}

fn key(inner: TermId, outer: TermId) -> u64
    ensures value { result ≡ inner * 2 ^ 32 + outer }
    ensures apart { outer < 2 ^ 32 }
{
    inner as u64 * (1 << 32) + outer as u64
}
