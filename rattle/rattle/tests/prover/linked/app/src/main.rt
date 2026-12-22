// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! It defines what `calls` uses, and `main` shares an item of each kind with that definition.

use access::thread_local;

trait Score {
    fn score(&self) -> u8;

    fn again(&self) -> u8 {
        self.score()
    }
}

impl Score for u8 {
    fn score(&self) -> u8 {
        *self
    }
}

#[derive(Clone, Copy)]
struct Card {
    rank: u8,
}

impl Score for Card {
    fn score(&self) -> u8 {
        self.rank
    }
}

static SEVEN: Card = Card { rank: 7 };

fn hidden() -> impl Score + Drop {
    SEVEN
}

thread_local! {
    static LAST: Option<u8> = None;
}

/// A second accessor, which only `main` uses.
mod again {
    use super::LAST::SLOT;
    use access::{destroy, replace, stage};

    #[uses(SLOT)]
    pub struct LocalKey;

    impl LocalKey {
        pub fn access(value: Option<Option<u8>>) -> Option<Option<u8>> {
            unsafe { replace(&raw const SLOT, value, destroy::<Option<u8>>, stage(&raw const SLOT)) }
        }
    }
}

struct Handler<level m> {
    pointer: fn<m>(u8),
}

impl<level m> Copy for Handler<m> {}

impl<level m> Clone for Handler<m> {
    fn clone(&self) -> Self {
        *self
    }
}

fn remember(value: u8) {
    LAST.replace(Some(value));
}

fn handle<level m>(handler: Handler<m>) -> impl Score + Drop {
    let pointer = handler.pointer;
    pointer(1);
    SEVEN
}

fn score() -> u8 {
    let card = SEVEN;
    let run = move || card.again();
    run()
}

#[unsafe(defines(declares::small))]
fn small() -> u8 {
    handle::<0>(Handler { pointer: remember });
    helps::at_most(score(), 10) + helps::at_most(hidden().score(), 10)
}

fn main() -> u8
    ensures { result ≤ 90 }
{
    again::LocalKey::access(None);
    let handler = Handler { pointer: remember };
    handle::<1>(handler).score();
    handle::<1>(handler);

    let (card, other) = (SEVEN, hidden());
    let run = move || other.score();
    let same = run() & card.again() & score().again();
    calls::twice() + helps::at_most(same, 50)
}
