// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Builds the logic's search tables.

use antt::Term;
use base::ItemId;
use quote::quote_id;
use stack::{Machine, Step};

/// The logic's `Table`, from a list for each id, in order. A crate's theorem exports just what it keeps.
#[never_panics]
pub fn table(lists: Lists) -> Term {
    stack::run(&mut Halving, lists)
}

type Lists = Vec<(ItemId, Term)>;

#[derive(Drop)]
struct Halving;

/// A term that waits for a half's table: the low half's while it holds `high`, then the high half's.
#[derive(Drop)]
struct Fork {
    term: Term,
    high: Option<Lists>,
}

impl Machine<Lists> for Halving {
    type Frame = Fork;

    type Value = Term;

    #[never_panics]
    fn start(&mut self, mut lists: Lists) -> Step<Lists, Fork, Term> {
        if lists.len() <= 1 {
            let only = lists.pop().map_or(quote::nil(), |(_, it)| it);
            return Step::Done(quote::cite("RattleGenerated", "Tables", "leaf").apply(only));
        }

        let high = lists.split_off(lists.len() / 2);
        let (least, _) = &high[0];
        let term = quote::cite("RattleGenerated", "Tables", "fork").apply(quote_id(*least));
        let high = Some(high);
        Step::Call(lists, Fork { term, high })
    }

    #[never_panics]
    fn resume(&mut self, fork: Fork, half: Term) -> Step<Lists, Fork, Term> {
        let term = fork.term.apply(half);
        match fork.high {
            Some(high) => Step::Call(high, Fork { term, high: None }),
            None => Step::Done(term),
        }
    }
}
