// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finds where each local's value is needed, by going back from each read to the writes before it.

ghost { from Rattle.o3_homes.specs.Bounds use AreBelow, IsGraph };

use crate::flow::{Flow, block_at, end_of};
use crate::rows::{Mention, Row};

/// A jump from this block. The next one to the same block has the number before `next`.
#[derive(Clone, Copy)]
pub(crate) struct Edge {
    pub(crate) source: usize,
    pub(crate) next: usize,
}

#[derive(Drop)]
pub(crate) struct Graph {
    /// For each block, the number after that of a jump to it, or zero.
    pub(crate) first: Vec<usize>,
    pub(crate) edges: Vec<Edge>,
}

/// How many steps back all the searches may take. A value that comes later keeps a home of its own.
const MOST_STEPS: usize = 1 << 22;

pub(crate) fn find(rows: &mut Vec<Row>, flow: &Flow)
    ensures { length rows.new ≡ length rows.old }
{
    if flow.starts.is_empty() {
        return;
    }
    let graph = graph_of(flow);
    let mut seen = vec![usize::MAX; flow.starts.len()];
    let mut steps = 0usize;
    for row in 0..rows.len() {
        if steps > MOST_STEPS {
            rows[row].uses.is_pinned = true;
        } else if !rows[row].reads.is_empty() && !rows[row].is_storage {
            let found = ranges(&rows[row], row, &flow.starts, &graph, &mut seen);
            steps = steps.saturating_add(found.len());
            let live = joined(&found);
            rows[row].uses.is_pinned |= has_label(&live, &flow.labels);
            rows[row].live = live;
        }
    }
}

/// No value stays in a shared home past a label.
fn has_label(live: &[u64], labels: &[u64]) -> bool {
    let (mut before, mut is_start) = (0, true);
    for &bound in live {
        let count = labels.partition_point(|&label| label < bound);
        if !is_start && count > before {
            return true;
        }
        (before, is_start) = (count, !is_start);
    }
    false
}

fn graph_of(flow: &Flow) -> Graph
    requires { 0 < length flow.now.starts }
    ensures { IsGraph result (length flow.now.starts) }
{
    let mut first = vec![0; flow.starts.len()];
    let mut edges = Vec::new();
    for jump in &flow.jumps {
        let (source, target) = (
            block_at(&flow.starts, jump.from),
            block_at(&flow.starts, jump.to),
        );
        edges.push(Edge {
            source,
            next: first[target],
        });
        first[target] = edges.len();
    }
    Graph { first, edges }
}

/// Gives them in order. `seen` has the mark for each block at whose start the value is needed.
fn ranges(
    row: &Row,
    mark: usize,
    starts: &[u64],
    graph: &Graph,
    seen: &mut Vec<usize>,
) -> Vec<(u64, u64)>
    requires {
        (0 < length starts.now)
        × IsGraph graph.now (length starts.now)
        × (length seen.old ≡ length starts.now)
    }
    ensures { length seen.new ≡ length seen.old }
{
    let mut found = Vec::new();
    let mut pending = Vec::new();
    for read in &row.reads {
        let block = block_at(starts, read.point);
        go_back(
            row,
            mark,
            starts,
            block,
            read.point,
            &mut found,
            seen,
            &mut pending,
        );
    }
    while let Some(block) = pending.pop() {
        let mut number = graph.first[block];
        while number > 0 {
            let edge = graph.edges[number - 1];
            let end = end_of(starts, edge.source);
            go_back(
                row,
                mark,
                starts,
                edge.source,
                end,
                &mut found,
                seen,
                &mut pending,
            );
            number = edge.next;
        }
    }
    found.sort_unstable();
    found
}

/// The value is needed at this point of the block.
fn go_back(
    row: &Row,
    mark: usize,
    starts: &[u64],
    block: usize,
    point: u64,
    found: &mut Vec<(u64, u64)>,
    seen: &mut Vec<usize>,
    pending: &mut Vec<usize>,
)
    requires {
        (block < length starts.now)
        × (length seen.old ≡ length starts.now)
        × AreBelow pending.old (length starts.now)
    }
    ensures {
        (length seen.new ≡ length seen.old)
        × AreBelow pending.new (length starts.now)
    }
{
    let start = starts[block];
    let written = last_write(&row.writes, point).max(last_write(&row.opens, point));
    found.push((written.max(start), point));
    if written < start && seen[block] != mark {
        seen[block] = mark;
        pending.push(block);
    }
}

/// The point of the last write up to this point, or zero.
fn last_write(writes: &[Mention], point: u64) -> u64 {
    let count = writes.partition_point(|write| write.point <= point);
    if count > 0 {
        writes[count - 1].point
    } else {
        0
    }
}

/// The bounds of the ranges, which are in order, once those that touch are one.
fn joined(ranges: &[(u64, u64)]) -> Vec<u64> {
    let mut bounds = Vec::new();
    let mut end = 0;
    for &(first, last) in ranges {
        if first > end {
            if end > 0 {
                bounds.push(end);
            }
            bounds.push(first);
        }
        end = end.max(last.saturating_add(1));
    }
    if end > 0 {
        bounds.push(end);
    }
    bounds
}
