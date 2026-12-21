// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Guesses how often a body runs for each call of its function.

use mir::{Body, Statement};

/// How many times a loop is taken to run.
const TURNS: u32 = 8;

/// Loops that nest more deeply than three count alike.
const HEAVIEST: u32 = ONCE.weight * TURNS * TURNS * TURNS;

#[derive(Clone, Copy)]
pub struct Heat {
    pub weight: u32,
    /// The weight where the innermost loop starts.
    outside: u32,
    /// The blocks inside that loop.
    blocks: u32,
    is_arm: bool,
}

/// It leaves room to halve the weight of nested arms.
pub const ONCE: Heat = Heat {
    weight: 16,
    outside: 16,
    blocks: 0,
    is_arm: false,
};

impl Heat {
    /// For the bodies that the statement holds.
    pub fn inside(self, statement: &Statement<'_>) -> Heat {
        match statement {
            Statement::Loop(_) => Heat {
                weight: self.weight.saturating_mul(TURNS).min(HEAVIEST),
                outside: self.weight,
                blocks: 0,
                is_arm: false,
            },
            Statement::Block(_) => Heat {
                blocks: self.blocks.saturating_add(1),
                ..self
            },
            Statement::Cond(..) | Statement::Switch(..) => Heat {
                weight: self.weight.div_ceil(2),
                is_arm: true,
                ..self
            },
            _ => self,
        }
    }

    /// An arm that leaves its loop runs at most once for all the turns.
    pub fn of(self, body: Body<'_>) -> Heat {
        let may_cool = self.is_arm && self.weight > self.outside.min(ONCE.weight);
        let most = if may_cool {
            self.most_for(body)
        } else {
            self.weight
        };
        Heat {
            weight: self.weight.min(most),
            is_arm: false,
            ..self
        }
    }

    /// By the arm's last statement.
    fn most_for(self, body: Body<'_>) -> u32 {
        let mut most = self.weight;
        for statement in body {
            most = match statement {
                Statement::Return(_) => ONCE.weight,
                Statement::Exit(depth) if depth > self.blocks => self.outside,
                _ => self.weight,
            };
        }
        most
    }
}
