// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What each object imports, which is all that it may use of the others.

use super::image::Image;
use object::{Declaration, Symbol};
use std::collections::{HashMap, HashSet};

/// Each with the number of times that it is listed.
#[derive(Drop)]
pub struct Imports {
    by_symbol: HashMap<u128, (Declaration, usize)>,
}

/// How the imports differ from those of the last link.
#[derive(Drop)]
pub struct Difference {
    pub added: Vec<Declaration>,
    pub dropped: HashSet<u128>,
}

impl Imports {
    /// They have passed a whole link, so a symbol has only one declaration.
    pub fn new(all: &[Declaration]) -> Self {
        let mut by_symbol = HashMap::with_capacity(all.len());
        for import in all {
            let count = count_in(&by_symbol, import);
            by_symbol.insert(
                import.symbol().key(),
                (import.clone(), count.saturating_add(1)),
            );
        }
        Imports { by_symbol }
    }

    pub fn has(&self, symbol: Symbol) -> bool {
        self.by_symbol.contains_key(&symbol.key())
    }

    pub fn has_any(&self, symbols: &HashSet<u128>) -> bool {
        if symbols.len() < self.by_symbol.len() {
            symbols.iter().any(|key| self.by_symbol.contains_key(key))
        } else {
            self.by_symbol.keys().any(|key| symbols.contains(key))
        }
    }

    /// Takes `new` in place of `old`, which are some of these. It gives `None` if a symbol would have
    /// two declarations.
    pub fn replace(
        &mut self,
        old: &[Declaration],
        new: &[Declaration],
        out: &mut Difference,
    ) -> Option<()> {
        'added: for import in new {
            if count_in(&self.by_symbol, import) == 0 {
                out.added.push(import.clone());
            }
        }
        'old: for import in old {
            self.remove(import.symbol())?;
        }
        'new: for import in new {
            self.add(import)?;
        }
        'dropped: for import in old {
            if !self.has(import.symbol()) {
                out.dropped.insert(import.symbol().key());
            }
        }
        Some(())
    }

    fn remove(&mut self, symbol: Symbol) -> Option<()> {
        let (import, count) = self.by_symbol.remove(&symbol.key())?;
        if count > 1 {
            self.by_symbol.insert(symbol.key(), (import, count - 1));
        }
        Some(())
    }

    fn add(&mut self, import: &Declaration) -> Option<()> {
        let count = count_in(&self.by_symbol, import);
        let listed = (import.clone(), count.saturating_add(1));
        let earlier = self.by_symbol.insert(import.symbol().key(), listed);
        if earlier.is_some() && count == 0 {
            None
        } else {
            Some(())
        }
    }

    /// Gives `None` unless each of these that is imported is defined with the same name and interface.
    pub fn check_some(&self, symbols: &[Symbol], image: &Image) -> Option<()> {
        for symbol in symbols {
            if let Some((import, _)) = self.by_symbol.get(&symbol.key()) {
                check(import, image)?;
            }
        }
        Some(())
    }
}

fn count_in(all: &HashMap<u128, (Declaration, usize)>, import: &Declaration) -> usize {
    match all.get(&import.symbol().key()) {
        Some((listed, count)) if listed.matches(import) => *count,
        _ => 0,
    }
}

pub fn check(import: &Declaration, image: &Image) -> Option<()> {
    if image.declaration(import.symbol())?.matches(import) {
        Some(())
    } else {
        None
    }
}
