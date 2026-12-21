// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Cuts make a binary tree. This finds the cheapest way to fold it into wide nodes.

#![dialect(Rust)]

use crate::cuts::Hint;
use crate::plan::{Item, Step};
use crate::tree::ROWS;
use kernel::LANES;

/// What a ray pays for each of these once it meets their box, where a node costs 1.
const HEAP: f32 = 0.7;
const ROW: f32 = 0.3;
const ONE_BALL: f32 = 0.8;
const ONE_BLOCK: f32 = 0.4;

/// `costs[k]` is the least that rays pay for a group that may take `k + 1` lanes of a node.
#[derive(Clone, Copy)]
pub struct Price {
    hint: Hint,
    items: usize,
    steps: usize,
    costs: [f32; LANES],
    is_narrow: bool,
}

impl Price {
    pub fn is_small(items: &[Item]) -> bool {
        items.len() <= 2 || (items.len() <= 8 && Hint::around(items).is_round)
    }

    pub fn uncut(items: &[Item], is_narrow: bool, steps: &mut Vec<Step>) -> Price {
        let mut apart = 0.0;
        for item in items {
            apart += item.hint.area()
                * if item.hint.is_round {
                    ONE_BALL
                } else {
                    ONE_BLOCK
                };
        }
        let mut costs = [f32::MAX; LANES];
        for k in items.len().saturating_sub(1)..LANES {
            costs[k] = apart;
        }
        let hint = Hint::around(items);
        let price = Price {
            hint,
            items: items.len(),
            steps: 1,
            costs,
            is_narrow,
        };
        price.or_whole(
            Step {
                lefts: 0,
                skip: 0,
                shares: [1; LANES],
                is_heap: false,
            },
            steps,
        )
    }

    /// Giants share the first lane. Their box holds most rays' starts, so it is tried first.
    pub fn both(left: Price, right: Price, has_giants: bool, steps: &mut Vec<Step>) -> Price {
        let (mut costs, mut shares) = ([f32::MAX; LANES], [0; LANES]);
        for k in 1..LANES {
            for own in 0..k {
                let cost = left.costs[own] + right.costs[k - 1 - own];
                if cost < costs[k] && (own == 0 || !has_giants) {
                    costs[k] = cost;
                    shares[k] = own as u8 + 1;
                }
            }
        }
        let price = Price {
            hint: left.hint.join(right.hint),
            items: left.items.saturating_add(right.items),
            steps: left.steps.saturating_add(right.steps).saturating_add(1),
            costs,
            ..left
        };
        price.or_whole(
            Step {
                lefts: left.items,
                skip: right.steps,
                shares,
                is_heap: false,
            },
            steps,
        )
    }

    /// A group may instead take a single lane, which leads to a node or to rows of balls.
    fn or_whole(self, step: Step, steps: &mut Vec<Step>) -> Price {
        let (area, mut costs, mut shares) = (self.hint.area(), self.costs, step.shares);
        // Without the kernel, eight lanes are quickest. The builder's other eight then go unused.
        let last = if self.is_narrow { 7 } else { LANES - 1 };
        let node = area + costs[last];
        let heap = area * (HEAP + ROW * self.items.div_ceil(LANES) as f32);
        let is_heap = self.hint.is_round && self.items <= 8 * ROWS && heap < node;
        let whole = if is_heap { heap } else { node };
        for k in 0..LANES {
            if whole < costs[k] {
                costs[k] = whole;
                shares[k] = 0;
            }
        }
        for spare in last + 1..LANES {
            shares[spare] = shares[spare % 8];
        }
        shares[0] = step.shares[last];
        steps.push(Step {
            shares,
            is_heap,
            ..step
        });
        Price { costs, ..self }
    }
}
