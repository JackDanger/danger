// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Compares levels, given the bounds that a function declares.

use statements::{Arguments, Level, LevelVariable, own_levels};
use types::ItemRef;

#[derive(Drop)]
pub(crate) struct Order {
    /// All that each further level is known to be at least.
    below_further: Vec<Level>,
    below_logic: Level,
}

impl Order {
    pub(crate) fn of(item: ItemRef<'_>) -> Self {
        let mut own = Arguments::none();
        own.levels = own_levels(item);

        let mut order = Order {
            below_further: Vec::new(),
            below_logic: Level::number(0),
        };
        for parameter in item.generics().levels() {
            let below = order.with_all_below(&own.level(parameter.least()));
            order.below_further.push(below);
        }
        order.below_logic = order.with_all_below(&own.level(item.generics().least_level()));
        order
    }

    fn with_all_below(&self, level: &Level) -> Level {
        let mut all = level.clone();
        for &(variable, added) in level.terms() {
            if let Some(below) = self.below(variable) {
                all = all.max(&below.plus(added));
            }
        }
        all
    }

    fn below(&self, variable: LevelVariable) -> Option<&Level> {
        match variable {
            LevelVariable::Logic => Some(&self.below_logic),
            LevelVariable::Further(index) => self.below_further.get(index as usize),
            _ => None,
        }
    }

    pub(crate) fn is_at_most(&self, low: &Level, high: &Level) -> bool {
        low.constant() <= least_value(&self.with_all_below(high)) && self.terms_are_below(low, high)
    }

    /// The same, for its variables alone.
    pub(crate) fn terms_are_below(&self, low: &Level, high: &Level) -> bool {
        let known = self.with_all_below(high);
        low.terms().iter().all(|term| {
            known
                .terms()
                .iter()
                .any(|it| it.0 == term.0 && term.1 <= it.1)
        })
    }

    pub(crate) fn are_equal(&self, one: &Level, other: &Level) -> bool {
        self.is_at_most(one, other) && self.is_at_most(other, one)
    }

    /// Without the parts that another part is at least, so that equal levels are `==`.
    pub(crate) fn simplified(&self, level: &Level) -> Level {
        let mut kept = Level::number(0);
        for &(variable, added) in level.terms() {
            kept = kept.max(&Level::variable(variable).plus(added));
        }
        for &(variable, added) in level.terms() {
            let others = kept.without(variable);
            if self.terms_are_below(&Level::variable(variable).plus(added), &others) {
                kept = others;
            }
        }

        let constant = Level::number(level.constant());
        if self.is_at_most(&constant, &kept) {
            kept
        } else {
            kept.max(&constant)
        }
    }
}

fn least_value(level: &Level) -> u32 {
    let mut least = level.constant();
    for term in level.terms() {
        least = least.max(term.1);
    }
    least
}
