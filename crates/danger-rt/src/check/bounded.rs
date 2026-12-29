//! How many steps a run may take before a goal holds.
//!
//! `P leads_to Q within K` assumes no fairness: every run from a state in which P holds must pass
//! one in which Q holds after K steps at the latest, whoever takes them. So the longest path that
//! avoids Q decides it, and a cycle that avoids Q has no longest path.
use std::io;

use super::graph::{Flags, Graph};

/// The run may avoid the goal for ever.
pub const ENDLESS: u32 = u32::MAX;
const OPEN: u32 = u32::MAX - 1;

/// For each state from which `starts` leads without the goal: after how many steps the goal holds
/// at the latest. All else is 0. A state without edges counts as one step away.
pub fn latest(edges: &Graph, starts: &Flags, goal: &Flags) -> io::Result<Vec<u32>> {
    let mut steps: Vec<u32> = Vec::new();
    steps.try_reserve_exact(edges.len()).map_err(io::Error::other)?;
    steps.resize(edges.len(), 0);
    let mut path: Vec<(usize, usize, u32)> = Vec::new();
    for start in 0..edges.len() {
        if steps[start] != 0 || !starts.get(start) || goal.get(start) {
            continue;
        }
        steps[start] = OPEN;
        path.push((start, 0, 0));
        while let Some((at, next, most)) = path.last_mut() {
            if let Some(edge) = edges.row(*at)?.get(*next) {
                *next += 1;
                if goal.get(edge.to) {
                    continue;
                }
                match steps[edge.to] {
                    0 => {
                        steps[edge.to] = OPEN;
                        path.push((edge.to, 0, 0));
                    }
                    OPEN => *most = ENDLESS,
                    known => *most = known.max(*most),
                }
                continue;
            }
            let all = if *most == ENDLESS { ENDLESS } else { *most + 1 };
            steps[*at] = all;
            path.pop();
            if let Some((_, _, most)) = path.last_mut() {
                *most = all.max(*most);
            }
        }
    }
    Ok(steps)
}

/// The process and the state of each step, and the step that the run returns to if it comes to a
/// state again.
pub type Run = (Vec<(usize, usize)>, Option<usize>);

/// A run of at most `most` steps from `start` that avoids the goal as long as it can.
pub fn longest(edges: &Graph, goal: &Flags, steps: &[u32], start: usize, most: usize) -> io::Result<Run> {
    let mut seen = std::collections::HashMap::from([(start, 0)]);
    let mut run = Vec::new();
    let mut at = start;
    while run.len() < most {
        let row = edges.row(at)?;
        let Some(edge) = row.iter().filter(|e| !goal.get(e.to)).max_by_key(|e| steps[e.to]) else { break };
        at = edge.to;
        run.push((edge.pid as usize, at));
        if let Some(&first) = seen.get(&at) {
            return Ok((run, Some(first)));
        }
        seen.insert(at, run.len());
    }
    Ok((run, None))
}

#[cfg(test)]
mod tests {
    use super::super::Edge;
    use super::*;

    fn flags(bits: u32, count: usize) -> Flags {
        let mut out = Flags::default();
        (0..count).for_each(|i| out.push(bits & 1 << i != 0));
        out
    }

    /// Whether the goal may be missing in `state` and after each of the next `left` steps.
    fn avoids(rows: &[Vec<usize>], goal: u32, state: usize, left: usize) -> bool {
        goal & 1 << state == 0 && (left == 0 || rows[state].iter().any(|&to| avoids(rows, goal, to, left - 1)))
    }

    #[test]
    fn the_longest_wait_is_what_every_run_of_a_random_graph_shows() {
        let mut seed = 7u64;
        let mut roll = |n: u64| {
            seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
            (seed >> 33) % n
        };
        let (mut endless, mut ended) = (0, 0);
        for _ in 0..3000 {
            let count = 2 + roll(5) as usize;
            let rows: Vec<Vec<usize>> = (0..count).map(|_| (0..roll(3)).map(|_| roll(count as u64) as usize).collect()).collect();
            let (start, goal) = (roll(1 << count) as u32, roll(1 << count) as u32);
            let mut graph = Graph::default();
            for (id, row) in rows.iter().enumerate() {
                for &to in row {
                    graph.push(Edge { to, pid: 0, sender: 0, spurious: false }).unwrap();
                }
                graph.finish_in_memory(id).unwrap();
            }
            graph.seal().unwrap();
            let (start, goal_flags) = (flags(start, count), flags(goal, count));
            let steps = latest(&graph, &start, &goal_flags).unwrap();
            for id in (0..count).filter(|&id| start.get(id)) {
                for most in 0..=count {
                    let late = avoids(&rows, goal, id, most);
                    assert_eq!(steps[id] as usize > most, late, "{rows:?} from {id} without {goal:b} in {most}");
                    if late {
                        let (run, back) = longest(&graph, &goal_flags, &steps, id, most).unwrap();
                        assert!(back.is_some() || run.len() == most, "{rows:?} from {id}: {run:?}");
                    }
                }
                endless += u32::from(steps[id] == ENDLESS);
                ended += u32::from(steps[id] != ENDLESS && steps[id] > 1);
            }
        }
        assert!(endless > 100 && ended > 100, "{endless} {ended}");
    }
}
