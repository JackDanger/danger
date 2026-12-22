// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Orders the functions, so that code that runs together lies together in the executable.

ghost { from std.List use Permᴰ as IsPermutation };

use super::jobs::Jobs;
use super::node::Done;
use std::cmp::Reverse;
use std::collections::HashMap;

/// Puts each function after the first one that names it, on a walk that starts from the functions
/// that nothing calls. A profile's order goes before that. The list runs from last to first.
pub fn arrange(jobs: &Jobs<'_, '_>, done: &mut Vec<Done>)
    ensures { IsPermutation done.old done.new }
{
    let places = places(jobs, done);
    done.sort_by_cached_key(|it| {
        let place = places.get(&it.id.to_bits()).copied();
        Reverse((jobs.plan.rank(it.id), place))
    });
}

/// Each function's place, by its id.
fn places(jobs: &Jobs<'_, '_>, done: &[Done]) -> HashMap<u64, usize> {
    let mut waiting = HashMap::new();
    for it in done {
        waiting.insert(it.id.to_bits(), it.leads_to.as_slice());
    }

    let mut places = HashMap::new();
    'uncalled: for node in 0..jobs.plan.node_count() {
        if jobs.plan.node(node).caller_count == 0 {
            follow(jobs.plan.id(node).to_bits(), &mut waiting, &mut places);
        }
    }
    'others: for node in 0..jobs.plan.node_count() {
        follow(jobs.plan.id(node).to_bits(), &mut waiting, &mut places);
    }
    places
}

/// Places the function and all that it leads to, unless they have places.
fn follow(first: u64, waiting: &mut HashMap<u64, &[u64]>, places: &mut HashMap<u64, usize>) {
    let mut stack = vec![first];
    while let Some(id) = stack.pop() {
        if let Some(named) = waiting.remove(&id) {
            places.insert(id, places.len());
            stack.extend_from_slice(named);
        }
    }
}
