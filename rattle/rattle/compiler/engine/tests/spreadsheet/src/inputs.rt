// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Queries that rely on their inputs being set.

ghost { from Rattle.spreadsheet.specs.Inputs use Names, Presumes, Uses };

use crate::cells::Key;
use engine::{Engine, Mode, Pending, Queries, Reader, Rules};
use pool::Pool;

/// Cell 0 says which cell to show, and this other cell is the least that is shown.
#[derive(Drop)]
struct AtLeast(u32);

impl Rules for AtLeast {
    type Key = Key;

    type Value = u32;

    ghost can_set = { λ _ _. ⊤ };

    ghost computes = { λ _ _ _. ⊤ };

    ghost needs = { λ _ _ _. ⊤ };

    ghost presumes = { Presumes };

    ghost names = { Names };

    #[total]
    fn is_unchanged(_key: Key, old: &u32, new: &u32) -> bool {
        *old == *new
    }
}

impl Queries<AtLeast> for AtLeast {
    ghost uses = { λ least. Uses least.field-0 };

    fn run(
        queries: &AtLeast,
        key: Key,
        reader: &mut Reader<'_, AtLeast>,
    ) -> Result<u32, Pending<Key>>
        panics_only_if { ⊥ }
    {
        match key {
            Key::Typed(_) => unreachable!(),
            Key::Shown(_) => {
                let target = *reader.get(Key::Typed(0))?;
                let number = *reader.get(Key::Typed(target))?;
                Ok(number.max(*reader.get(Key::Typed(queries.0))?))
            }
        }
    }
}

#[test]
#[partial]
fn a_query_finds_its_inputs() {
    let mut sheet = Engine::<AtLeast>::new(Mode::Incremental);
    sheet.set(Key::Typed(1), 5);
    sheet.set(Key::Typed(2), 7);
    sheet.set(Key::Typed(0), 2);
    assert!(engine::build(&mut sheet, &AtLeast(1), &[Key::Shown(0)], &Pool::new(1)).is_ok());
    assert!(sheet.get(Key::Shown(0)).copied() == Some(7));
}
