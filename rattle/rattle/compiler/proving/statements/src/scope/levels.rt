// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Universe levels, as a scope's values have them.

use super::Arguments;
use base::checked;
use types::{Head, HeadRef, ItemRef, TypeRef};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum LevelVariable {
    Logic,
    /// One of the further levels of the scope's item.
    Further(u32),
    /// One that is being inferred.
    Unknown(u32),
    /// A witness's, until it is fitted to its bound. If nothing decides it, it is the logic's.
    Unfitted,
}

/// The greatest of a number and of some variables, each with a number added.
#[derive(Clone, Debug, Drop, PartialEq)]
pub struct Level {
    /// It is 0 unless it is greater than each number that is added.
    constant: u32,
    /// In the order of the variables, each once.
    terms: Vec<(LevelVariable, u32)>,
}

impl Level {
    pub fn number(constant: u32) -> Self {
        Level {
            constant,
            terms: Vec::new(),
        }
    }

    pub fn variable(variable: LevelVariable) -> Self {
        Level {
            constant: 0,
            terms: vec![(variable, 0)],
        }
    }

    pub fn logic() -> Self {
        Level::variable(LevelVariable::Logic)
    }

    /// A level of the scope's own item.
    pub fn own(written: types::Level) -> Self {
        if let Some(unknown) = written.as_inferred() {
            return Level::variable(LevelVariable::Unknown(unknown));
        }

        let mut level = Level::number(written.constant());
        if let Some(added) = written.above_logic() {
            level.include(LevelVariable::Logic, added);
        }
        for index in 0..limits::MAX_LEVELS {
            if let Some(added) = written.above_declared(index) {
                level.include(LevelVariable::Further(index), added);
            }
        }
        level
    }

    pub fn constant(&self) -> u32 {
        self.constant
    }

    /// Each variable, with what is added to it.
    pub fn terms(&self) -> &[(LevelVariable, u32)] {
        &self.terms
    }

    /// Its one term, if it has nothing else.
    pub fn only_term(&self) -> Option<(LevelVariable, u32)> {
        match self.terms.as_slice() {
            [only] if self.constant == 0 => Some(*only),
            _ => None,
        }
    }

    pub fn mentions(&self, variable: LevelVariable) -> bool {
        self.terms.iter().any(|it| it.0 == variable)
    }

    pub fn is_fitted(&self) -> bool {
        !self.mentions(LevelVariable::Unfitted)
    }

    pub fn plus(&self, more: u32) -> Self {
        let mut sum = Level::number(self.constant.saturating_add(more));
        for &(variable, added) in &self.terms {
            sum.include(variable, added.saturating_add(more));
        }
        sum
    }

    /// The level that is this much less, if each of its parts shows that there is one.
    pub fn minus(&self, less: u32) -> Option<Self> {
        let mut difference = Level::number(self.constant.saturating_sub(less));
        if self.terms.is_empty() && self.constant < less {
            return None;
        }
        for &(variable, added) in &self.terms {
            difference.include(variable, added.checked_sub(less)?);
        }
        Some(difference)
    }

    pub fn max(&self, other: &Level) -> Self {
        let mut greater = Level::number(self.constant.max(other.constant));
        for &(variable, added) in self.terms.iter().chain(other.terms.iter()) {
            greater.include(variable, added);
        }
        greater
    }

    pub fn replacing(&self, old: LevelVariable, new: &Level) -> Self {
        let mut replaced = Level::number(self.constant);
        for &(variable, added) in &self.terms {
            if variable == old {
                replaced = replaced.max(&new.plus(added));
            } else {
                replaced.include(variable, added);
            }
        }
        replaced
    }

    pub fn without(&self, old: LevelVariable) -> Self {
        let mut rest = self.clone();
        rest.terms.retain(|it| it.0 != old);
        rest
    }

    /// As a header has it. There is none while it has an unknown, or past the limits.
    pub fn in_header(&self) -> Option<types::Level> {
        let mut written = types::Level::number(self.constant)?;
        for &(variable, added) in &self.terms {
            let term = match variable {
                LevelVariable::Logic | LevelVariable::Unfitted => types::Level::LOGIC,
                LevelVariable::Further(index) => types::Level::declared(index)?,
                LevelVariable::Unknown(_) => return None,
            };
            written = written.max(term.plus(added)?);
        }
        Some(written)
    }

    fn include(&mut self, variable: LevelVariable, added: u32) {
        if self.constant <= added {
            self.constant = 0;
        }
        let position = self.terms.partition_point(|it| it.0 < variable);
        match self.terms.get_mut(position) {
            Some(found) if found.0 == variable => found.1 = found.1.max(added),
            _ => self.terms.insert(position, (variable, added)),
        }
    }
}

impl Arguments<'_> {
    /// A further level that has no argument is the logic's.
    pub fn level(&self, written: types::Level) -> Level {
        let own = Level::own(written);
        let mut level = Level::number(own.constant);
        for &(variable, added) in &own.terms {
            match variable {
                LevelVariable::Further(index) => match self.levels.get(index as usize) {
                    Some(argument) => level = level.max(&argument.plus(added)),
                    None => level.include(LevelVariable::Logic, added),
                },
                other => level.include(other, added),
            }
        }
        level
    }

    /// Those of a header's type, at these arguments.
    pub(crate) fn levels_of(&self, ty: TypeRef<'_>) -> Vec<Level> {
        let (head, mut levels) = (ty.head_ref(), Vec::new());
        for index in 0..level_count(&head) {
            levels.push(match ty.levels().get(index) {
                Some(Some(written)) => self.level(*written),
                _ => unwritten_level(&head),
            });
        }
        levels
    }
}

/// How many levels a type, a bound or a witness has. A built-in witness has its trait's.
pub fn level_count(head: &HeadRef<'_>) -> usize {
    match head {
        HeadRef::Named(it) => it.item().generics().levels().len(),
        HeadRef::Impl(it) => it.item().generics().levels().len(),
        HeadRef::Bound { of, .. } | HeadRef::BuiltIn(of) => of.item().generics().levels().len(),
        HeadRef::Plain(head) => matches!(head, Head::Function { .. }) as usize,
    }
}

/// What each of them is where none is given.
pub fn unwritten_level(head: &HeadRef<'_>) -> Level {
    match head {
        HeadRef::Impl(_) | HeadRef::BuiltIn(_) => Level::variable(LevelVariable::Unfitted),
        _ => Level::logic(),
    }
}

/// The item's further levels, as its own scope has them.
pub fn own_levels(item: ItemRef<'_>) -> Vec<Level> {
    let mut levels = Vec::new();
    for index in 0..checked::to_u32(item.generics().levels().len()) {
        levels.push(Level::variable(LevelVariable::Further(index)));
    }
    levels
}
