// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Where each round's files stay.

use super::transcript::{Transcript, Tries};
use base::ItemId;
use std::cell::OnceCell;
use std::sync::Arc;
use syntax::ParsedFile;
use types::FullName;

pub(super) type Written = (ItemId, FullName, Arc<ParsedFile>);

/// Holds one round's files, each with its id and its module, while later rounds borrow from them.
pub(super) type Round = OnceCell<Vec<Written>>;

/// A block of rounds, which is made only when the earlier blocks are used up.
#[derive(Drop)]
pub struct Rounds {
    made: OnceCell<Vec<Round>>,
    // Only the first block has these two.
    pub(super) earlier: Option<Transcript>,
    pub(super) tries: OnceCell<Tries>,
}

impl Rounds {
    /// Each block gets twice the rounds of the one before, so these never run out.
    pub fn enough() -> Vec<Rounds> {
        let mut all = Vec::new();
        for _ in 0..usize::BITS {
            all.push(Rounds {
                made: OnceCell::new(),
                earlier: None,
                tries: OnceCell::new(),
            });
        }
        all
    }

    /// The same, for the sources and dependencies that the transcript is of.
    pub fn repeating(earlier: Option<Transcript>) -> Vec<Rounds> {
        let mut all = Rounds::enough();
        if let Some(first) = all.first_mut() {
            first.earlier = earlier;
        }
        all
    }

    pub(super) fn make(&self, count: usize) -> &[Round] {
        let mut rounds = Vec::new();
        for _ in 0..count {
            rounds.push(Round::new());
        }
        self.made.get_or_insert(rounds).as_slice()
    }
}
