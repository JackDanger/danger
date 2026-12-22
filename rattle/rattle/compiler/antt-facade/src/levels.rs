// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Universe levels, over those that a definition takes.

use std::collections::BTreeMap;

/// The greatest of a number, and of some levels with a number added to each.
#[derive(Clone, Debug, Default, Hash, PartialEq, Eq, PartialOrd, Ord)]
pub struct Level {
    /// It is left to antt, and the other fields say nothing.
    pub(crate) is_blank: bool,
    /// It is at least each number that is added.
    pub(crate) constant: u32,
    pub(crate) above_logic: Option<u32>,
    /// By the further level's index.
    pub(crate) above_further: BTreeMap<u32, u32>,
}

impl Level {
    pub fn number(constant: u32) -> Level {
        Level {
            constant,
            ..Level::default()
        }
    }

    pub fn blank() -> Level {
        Level {
            is_blank: true,
            ..Level::default()
        }
    }

    pub(crate) fn logic() -> Level {
        let mut level = Level::default();
        level.raise_to_logic(0);
        level
    }

    pub(crate) fn further(index: u32) -> Level {
        let mut level = Level::default();
        level.raise_to_further(index, 0);
        level
    }

    pub fn raise_to_logic(&mut self, steps: u32) {
        self.above_logic = self.above_logic.max(Some(steps));
        self.constant = self.constant.max(steps);
    }

    pub fn raise_to_further(&mut self, index: u32, steps: u32) {
        let known = self.above_further.entry(index).or_default();
        *known = steps.max(*known);
        self.constant = self.constant.max(steps);
    }

    pub(crate) fn raise_to(&mut self, other: &Level, steps: u32) {
        self.constant = self.constant.max(other.constant.saturating_add(steps));
        if let Some(above) = other.above_logic {
            self.raise_to_logic(above.saturating_add(steps));
        }
        for (&index, above) in &other.above_further {
            self.raise_to_further(index, above.saturating_add(steps));
        }
    }

    /// Puts these in the place of the further levels.
    pub(crate) fn at(&self, arguments: &[Level]) -> Level {
        let mut level = Level {
            above_further: BTreeMap::new(),
            ..self.clone()
        };
        for (&index, &steps) in &self.above_further {
            if let Some(argument) = arguments.get(index as usize) {
                level.raise_to(argument, steps);
            }
        }
        level
    }
}

#[derive(Clone, Debug, Default, Hash, PartialEq, Eq, PartialOrd, Ord)]
pub struct Levels(pub(crate) Vec<Level>);

impl Levels {
    pub fn push(&mut self, level: Level) {
        self.0.push(level);
    }
}

/// The levels that a definition takes before the logic's, and what it assumes of them all.
#[derive(Clone, Debug, Default, Hash, PartialEq, Eq)]
pub struct Signature {
    pub(crate) further: Vec<Parameter>,
    /// The logic's level is at least this.
    pub(crate) least: Level,
    pub(crate) is_optional: bool,
    pub(crate) may_be_empty: bool,
    pub(crate) has_no_level: bool,
    pub(crate) has_no_instance: bool,
}

#[derive(Clone, Debug, Hash, PartialEq, Eq)]
pub(crate) struct Parameter {
    pub(crate) name: String,
    /// Definitions that have the same key mean the same level, unless a citation says otherwise.
    pub(crate) key: u64,
    pub(crate) least: Level,
}

impl Signature {
    pub fn above(least: Level) -> Signature {
        Signature {
            least,
            ..Signature::default()
        }
    }

    /// The logic's level is at least this one too.
    pub fn push(&mut self, name: &str, key: u64, least: Level) {
        self.least.raise_to_further(self.further.len() as u32, 0);
        self.least.raise_to(&least, 0);
        let name = name.to_string();
        self.further.push(Parameter { name, key, least });
    }

    /// A definition that doesn't use its further levels doesn't take them.
    pub fn make_optional(&mut self) {
        self.is_optional = true;
    }

    /// The definition doesn't take the logic's level either, so it can cite nothing that does.
    pub fn leave_out_level(&mut self) {
        self.has_no_level = true;
    }

    /// The definition takes no level at all unless it needs one.
    pub fn allow_empty(&mut self) {
        self.may_be_empty = true;
    }

    pub fn leave_out_instance(&mut self) {
        self.has_no_instance = true;
    }

    /// It is left to antt if there is none.
    pub(crate) fn level_named(&self, name: &str) -> Level {
        let found = self.further.iter().position(|it| it.name == name);
        found.map_or(Level::blank(), |index| Level::further(index as u32))
    }

    /// What a citation that writes no levels passes: the same level if there is one, or else the logic's.
    pub(crate) fn passes_for(&self, keys: &[u64]) -> Vec<Level> {
        let own = |key: &u64| match self.further.iter().position(|it| it.key == *key) {
            Some(index) => Level::further(index as u32),
            None => Level::logic(),
        };
        keys.iter().map(own).collect()
    }
}
