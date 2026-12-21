// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A query that doesn't read the same keys on every run.

use crate::cells::Key;
use engine::{Engine, Mode, Pending, Queries, Reader, Rules};
use pool::Pool;

/// One of cells 0 and 1 copies the other. Which one is no input, so the engine can't see it change.
#[derive(Drop)]
struct Copier(u32);

impl Rules for Copier {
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

impl Queries<Copier> for Copier {
    ghost uses = { λ _ _. ⊥ };

    fn run(queries: &Copier, key: Key, reader: &mut Reader<'_, Copier>) -> Result<u32, Pending<Key>>
        panics_only_if { ⊥ }
    {
        let source = if key == Key::Shown(queries.0) {
            Key::Shown(queries.0 ^ 1)
        } else {
            Key::Typed(0)
        };
        Ok(*reader.get(source)?)
    }
}

#[test]
#[partial]
fn a_cycle_through_an_old_read_is_no_cycle() {
    let mut sheet = Engine::<Copier>::new(Mode::Incremental);

    // The second time, cell 1 waits for cell 0, whose old reads say that it waits for cell 1.
    for copier in 0..2u32 {
        sheet.set(Key::Typed(0), copier);
        let goals = [Key::Shown(copier)];
        assert!(engine::build(&mut sheet, &Copier(copier), &goals, &Pool::new(1)).is_ok());
        assert!(sheet.get(Key::Shown(copier)).copied() == Some(copier));
    }
}
