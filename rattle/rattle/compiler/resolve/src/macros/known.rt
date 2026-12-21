// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A macro that a crate may call.

use base::ItemId;
use expansion::{Macro, SavedMacro};
use memo::{Memo, Suits};

#[derive(Drop)]
pub(crate) enum KnownMacro {
    Own(Macro),
    Saved(Saved),
}

/// It is read on first use.
#[derive(Drop)]
pub(crate) struct Saved {
    rules: SavedMacro,
    cell: Memo<ItemId, Loaded>,
}

#[derive(Drop)]
struct Loaded {
    value: Option<Macro>,
}

impl Suits<ItemId> for Loaded {
    ghost suits = { λ _ _. Unit {0} };
}

impl KnownMacro {
    pub(crate) fn of(id: ItemId, rules: &SavedMacro) -> KnownMacro {
        let (rules, cell) = (rules.clone(), Memo::new(&id));
        KnownMacro::Saved(Saved { rules, cell })
    }

    pub(crate) fn each_of(saved: &[(ItemId, SavedMacro)]) -> Vec<(ItemId, KnownMacro)> {
        let mut all = Vec::with_capacity(saved.len());
        for (id, rules) in saved {
            all.push((*id, KnownMacro::of(*id, rules)));
        }
        all
    }

    /// It is `None` if the compiler didn't write the interface.
    pub(crate) fn rules(&self) -> Option<&Macro> {
        match self {
            KnownMacro::Own(rules) => Some(rules),
            KnownMacro::Saved(saved) => saved.loaded(),
        }
    }

    pub(crate) fn as_saved(&self) -> Option<&SavedMacro> {
        match self {
            KnownMacro::Own(_) => None,
            KnownMacro::Saved(saved) => Some(&saved.rules),
        }
    }

    pub(crate) fn save(&self) -> SavedMacro {
        match self {
            KnownMacro::Own(rules) => rules.save(),
            KnownMacro::Saved(saved) => saved.rules.clone(),
        }
    }

    pub(crate) fn is_same(&self, other: &KnownMacro) -> bool {
        match (self, other) {
            (KnownMacro::Saved(a), KnownMacro::Saved(b)) => a.rules.is_same(&b.rules),
            _ => matches!((self.rules(), other.rules()), (Some(a), Some(b)) if a.is_same(b)),
        }
    }
}

impl Saved {
    fn loaded(&self) -> Option<&Macro> {
        let loaded = match self.cell.get() {
            Some(loaded) => loaded,
            None => self.cell.fill(Loaded {
                value: Macro::load(&self.rules).ok(),
            }),
        };
        loaded.value.as_ref()
    }
}
