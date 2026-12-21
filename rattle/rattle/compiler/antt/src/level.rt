// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Universe levels, over those that a definition takes.

use base::Name;

/// The greatest of a number, and of some levels with a number added to each.
#[derive(Clone, Drop)]
pub struct Level {
    is_blank: bool,
    constant: u32,
    above_logic: Option<u32>,
    above_further: Vec<(u32, u32)>,
}

impl Level {
    pub fn number(constant: u32) -> Self {
        Level {
            is_blank: false,
            constant,
            above_logic: None,
            above_further: Vec::new(),
        }
    }

    /// One for antt to find, as an argument of a global.
    pub fn blank() -> Self {
        let mut level = Level::number(0);
        level.is_blank = true;
        level
    }

    pub fn raise_to_logic(&mut self, steps: u32) {
        self.above_logic = Some(steps.max(self.above_logic.unwrap_or(0)));
    }

    /// The further level with this index in the definition's signature.
    pub fn raise_to_further(&mut self, index: u32, steps: u32) {
        self.above_further.push((index, steps));
    }

    pub fn is_blank(&self) -> bool {
        self.is_blank
    }

    pub fn constant(&self) -> u32 {
        self.constant
    }

    pub fn above_logic(&self) -> Option<u32> {
        self.above_logic
    }

    pub fn above_further(&self) -> &[(u32, u32)] {
        self.above_further.as_slice()
    }
}

/// The levels that a definition takes besides the logic's, and what it assumes of them all. The logic's
/// is at least each of them, and as high as the items that it cites ask for.
#[derive(Clone, Drop)]
pub struct Signature {
    least: Level,
    further: Vec<LevelParameter>,
    is_optional: bool,
    may_be_empty: bool,
    has_no_level: bool,
    has_no_instance: bool,
}

#[derive(Clone, Drop)]
pub(crate) struct LevelParameter {
    pub(crate) name: Name,
    pub(crate) key: u64,
    pub(crate) least: Level,
}

impl Signature {
    /// Just the logic's level, of which it assumes nothing.
    pub fn plain() -> Self {
        Signature::above(Level::number(0))
    }

    /// The logic's level is at least `least`.
    pub fn above(least: Level) -> Self {
        Signature {
            least,
            further: Vec::new(),
            is_optional: false,
            may_be_empty: false,
            has_no_level: false,
            has_no_instance: false,
        }
    }

    /// Not even the logic's level, so a snippet can name the definition without one.
    pub fn empty() -> Self {
        let mut signature = Signature::plain();
        signature.has_no_level = true;
        signature
    }

    /// A citation that writes no levels passes the one with the same key, or else the logic's.
    pub fn push(&mut self, name: &Name, key: u64, least: Level) {
        self.further.push(LevelParameter {
            name: name.clone(),
            key,
            least,
        });
    }

    /// A definition that doesn't use its further levels doesn't take them.
    pub fn make_optional(&mut self) {
        self.is_optional = true;
    }

    /// The definition takes no level at all unless it needs one.
    pub fn allow_empty(&mut self) {
        self.may_be_empty = true;
    }

    pub(crate) fn may_be_empty(&self) -> bool {
        self.may_be_empty
    }

    /// The definition doesn't take its module's instance.
    pub fn leave_out_instance(&mut self) {
        self.has_no_instance = true;
    }

    pub(crate) fn has_no_instance(&self) -> bool {
        self.has_no_instance
    }

    pub(crate) fn is_optional(&self) -> bool {
        self.is_optional
    }

    pub(crate) fn has_no_level(&self) -> bool {
        self.has_no_level
    }

    pub(crate) fn least(&self) -> &Level {
        &self.least
    }

    pub(crate) fn further(&self) -> &[LevelParameter] {
        self.further.as_slice()
    }
}
