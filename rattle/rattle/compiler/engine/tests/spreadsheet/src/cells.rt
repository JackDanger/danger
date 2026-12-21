// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

ghost { from Rattle.spreadsheet.specs.SameKeys use is_exact };

use engine::QueryKey;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Key {
    /// An input: what was typed into this cell.
    Typed(u32),

    /// A query: the number that this cell shows.
    Shown(u32),
}

impl QueryKey for Key {
    ghost eq_is_exact = { is_exact (λ _ _. refl) (λ _ _. refl) (λ _ _. refl) λ _ _. refl };
}

#[derive(Clone, Copy)]
pub enum Value {
    Text(Formula),
    Number(u32),
}

#[derive(Clone, Copy)]
pub enum Formula {
    Constant(u32),

    /// The larger of two cells.
    Max(u32, u32),

    /// The cell whose number this cell shows.
    Indirect(u32),
}
