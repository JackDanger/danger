// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Orders items so that no long one begins last.

use super::SolvedItem;
use limits::CHUNKS_PER_SHARE;
use pool::Pool;

/// Groups the items' positions into few enough tasks that the pool hands them out one at a time.
#[never_panics]
pub fn heaviest_first(items: &[&SolvedItem<'_>], pool: &Pool) -> Vec<Vec<usize>> {
    let (mut weighed, mut total) = (Vec::new(), 0usize);
    for (position, item) in items.iter().enumerate() {
        let weight = weight_of(item);
        total = total.saturating_add(weight);
        weighed.push((usize::MAX.saturating_sub(weight), position, weight));
    }
    weighed.sort_unstable();

    let count = pool
        .threads()
        .saturating_mul(CHUNKS_PER_SHARE)
        .saturating_mul(2);
    let most = total.checked_div(count).unwrap_or(total);
    let (mut tasks, mut task, mut filled) = (Vec::new(), Vec::new(), 0usize);
    for (_, position, weight) in weighed {
        task.push(position);
        filled = filled.saturating_add(weight);
        if filled > most {
            tasks.push(std::mem::replace(&mut task, Vec::new()));
            filled = 0;
        }
    }
    tasks.push(task);
    tasks
}

/// What any body costs, as so many of its points would.
const POINTS_FOR_A_BODY: usize = 32;

#[never_panics]
fn weight_of(item: &SolvedItem<'_>) -> usize {
    let mut points = 1usize;
    for (_, body) in item.item.bodies() {
        let own = body.function().body();
        let count = own.end().index().saturating_sub(own.start().index()) as usize;
        points = points.saturating_add(count.saturating_add(POINTS_FOR_A_BODY));
    }
    points
}

/// Puts what the tasks gave back in the items' order.
#[never_panics]
pub fn in_order<T: Drop>(done: Vec<Vec<(usize, T)>>, count: usize) -> Vec<Option<T>> {
    let mut all = Vec::new();
    for _ in 0..count {
        all.push(None);
    }
    for task in done {
        for (position, it) in task {
            if let Some(place) = all.get_mut(position) {
                *place = Some(it);
            }
        }
    }
    all
}
