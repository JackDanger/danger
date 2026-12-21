// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The decision procedure: linear equations and inequalities with whole coefficients, over unknowns from 0 up.

mod front;
mod lattice;
mod narrow;
mod reduce;
mod simplex;
mod tableau;

use crate::int::Int;

/// `c + Σ k·x ≥ 0`, or `= 0` if `eq`. `a` has the variables `x` in rising order, each with a coefficient `k` other than 0.
#[derive(Clone, Hash, PartialEq, Eq, Debug)]
pub struct Constraint {
    pub c: Int,
    pub a: Vec<(usize, Int)>,
    pub eq: bool,
}

pub enum Answer {
    Refuted(Refutation),
    /// a point that satisfies all, by variable
    Values(Vec<Int>),
    /// the steps ran out
    Stopped,
}

/// Why the constraints cannot all hold. The first block refutes them.
///
/// Facts are numbered as on a stack: first the given constraints, then one number for each claim of the blocks on the way down.
/// In the block that proves a claim its number stands for the denial, `-row - 1 ≥ 0`; after it, for the claim.
#[derive(Clone, Default, Debug)]
pub struct Refutation {
    /// how many constraints were given
    pub given: usize,
    pub blocks: Vec<Block>,
}

#[derive(Clone, Default, Debug)]
pub struct Block {
    /// each an inequality, with the block that refutes its denial
    pub claims: Vec<(Constraint, usize)>,
    /// Facts with their factors, which are above 0 but for an equation's. The sum has no coefficient above 0, and a constant below 0
    /// (Farkas).
    pub clash: Vec<(usize, Int)>,
}

impl Refutation {
    /// Which given constraints stand in a clash, the lowest number first.
    pub fn rows_used(&self) -> Vec<usize> {
        let all = self.blocks.iter().flat_map(|it| &it.clash);
        let mut used = Vec::from_iter(all.map(|it| it.0).filter(|&it| it < self.given));
        used.sort_unstable();
        used.dedup();
        used
    }
}

/// What a question took: steps in all, and those of them that went into long numbers.
#[derive(Clone, Copy, Default, Debug)]
pub struct Spent {
    pub steps: u64,
    #[allow(dead_code, reason = "for a caller that counts long arithmetic apart")]
    pub long: u64,
}

/// Decides the constraints, whose variables are below `vars`, within `most` steps. The caller pays what was spent, and is to count
/// the rows that it hands over: a first look at each is not in it.
pub fn decide(all: &[Constraint], vars: usize, most: u64) -> (Answer, Spent) {
    simplex::decide(all, vars, most)
}

#[cfg(test)]
mod tests;
