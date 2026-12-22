// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use super::*;

#[derive(Default)]
pub struct State {
    /// how deep the searches for a ground tree are nested; of the outermost, its start and the trial around it
    depth: u32,
    began: u64,
    outer: u64,
    /// the work at which the next may begin, and how often its allowance has doubled
    from: u64,
    doubled: u32,
    not_ground: std::collections::BTreeSet<(u64, u64)>,
}

impl State {
    pub fn begin_task(&mut self) {
        *self = State::default();
    }
}

#[inline(always)]
pub fn is_leaf(v: T) -> bool {
    matches!(tag(v), NAT | BIG) || tag(v) == CON && len(v) == 0
}

/// Whether to compute a composite all the way down, which is a trial. After one that was in vain, as much other work is done first.
#[inline(always)]
pub fn begin_grounding(a: &mut Advice, cap: T) -> bool {
    if is_leaf(cap) {
        return true;
    }
    if a.kan.depth == 0 {
        if a.spent < a.kan.from {
            return false;
        }
        (a.kan.began, a.kan.outer) = (a.spent, begin_trial(a, 1 << (14 + a.kan.doubled.min(36))));
    }
    a.kan.depth += 1;
    true
}

#[inline(always)]
pub fn end_grounding(a: &mut Advice, cap: T, found: bool) {
    if is_leaf(cap) {
        return;
    }
    a.kan.depth -= 1;
    if a.kan.depth == 0 {
        let whole = end_trial(a, a.kan.outer);
        a.kan.doubled += u32::from(!whole && !cut(a));
        if !found {
            a.kan.from = 2 * a.spent - a.kan.began;
        }
    }
}

pub fn not_ground(a: &mut Advice, cx: T, v: T) -> bool {
    tick(a, 1)
        || a.kan
            .not_ground
            .contains(&(store::word(cx), store::word(v)))
}

pub fn found_not_ground(a: &mut Advice, cx: T, v: T) {
    if !cut(a) {
        a.kan.not_ground.insert((store::word(cx), store::word(v)));
    }
}

/// Whether an entry of the tuple looks like one of a tuple that a rule has written.
#[inline(always)]
pub fn projects(tuple: T) -> bool {
    (0..len(tuple)).map(|k| kid(tuple, k)).any(|x| {
        tag(x) == PROJ
            && (tag(kid(x, 0)) == TUPLE
                || tag(kid(x, 0)) == APP && former(kid(kid(x, 0), 0)) == LAM)
    })
}
