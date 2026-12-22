// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `peek` against `get`, with queries that promise nothing.

use crate::cells::Key;
use engine::{Engine, Mode, Pending, Queries, Reader, Rules};
use pool::Pool;
use std::sync::atomic::{AtomicBool, Ordering};

/// Cell 0 shows what is typed there, and every other cell copies it.
#[derive(Drop)]
struct Copies {
    peeked_wrong: AtomicBool,
}

impl Rules for Copies {
    type Key = Key;

    type Value = u32;

    ghost can_set = { λ _ _. ⊤ };

    ghost computes = { λ _ _ _. ⊤ };

    ghost needs = { λ _ _ _. ⊤ };

    ghost presumes = { λ _ _. ⊥ };

    ghost names = { λ _ _ _. ⊥ };

    #[total]
    fn is_unchanged(_key: Key, old: &u32, new: &u32) -> bool {
        *old == *new
    }
}

impl Queries<Copies> for Copies {
    ghost uses = { λ _ _. ⊥ };

    fn run(queries: &Copies, key: Key, reader: &mut Reader<'_, Copies>) -> Result<u32, Pending<Key>>
        panics_only_if { ⊥ }
    {
        let source = if key == Key::Shown(0) {
            Key::Typed(0)
        } else {
            Key::Shown(0)
        };
        let peeked = reader.peek(source).copied();
        match reader.get(source) {
            Ok(value) => {
                if peeked != Some(*value) {
                    queries.peeked_wrong.store(true, Ordering::Relaxed);
                }
                Ok(*value)
            }
            Err(pending) => {
                if peeked.is_some() {
                    queries.peeked_wrong.store(true, Ordering::Relaxed);
                }
                Err(pending)
            }
        }
    }
}

#[test]
#[partial]
fn peek_sees_only_what_get_sees() {
    let mut sheet = Engine::<Copies>::new(Mode::Incremental);
    let copies = Copies {
        peeked_wrong: AtomicBool::new(false),
    };

    // The second time, cell 0 has a stale value when it is peeked at.
    for cell in 1..3u32 {
        sheet.set(Key::Typed(0), cell);
        assert!(engine::build(&mut sheet, &copies, &[Key::Shown(cell)], &Pool::new(1)).is_ok());
        assert!(sheet.get(Key::Shown(cell)).copied() == Some(cell));
    }
    assert!(!copies.peeked_wrong.load(Ordering::Relaxed));
}
