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

/// For each state from which `starts` leads without the goal: how many ticks may pass before the
/// goal holds at the latest, where a tick is a step of a process that `tick` names. A cycle that
/// avoids the goal and has a tick in it has no bound. A cycle of other steps only is bounded by
/// what leaves it: whether a run may stay in it for ever is fairness's question, which the
/// `leads_to` that every tick bound comes with has already answered. All else is 0.
pub fn latest_ticks(edges: &Graph, starts: &Flags, goal: &Flags, tick: &dyn Fn(u16) -> bool, idle: usize) -> io::Result<Vec<u32>> {
    const NONE: u32 = u32::MAX;
    let count = edges.len();
    // Each idle process first comes to its first statement, before anyone else moves: those steps,
    // the first `idle` from the initial state, are no ticks.
    let mut prelude = vec![false; count];
    let mut level = vec![0usize];
    for _ in 0..idle {
        let mut next = Vec::new();
        for &at in &level {
            if at < count && !prelude[at] {
                prelude[at] = true;
                next.extend(edges.row(at)?.iter().filter(|e| tick(e.pid)).map(|e| e.to));
            }
        }
        level = next;
    }
    let tick = |from: usize, pid: u16| !prelude[from] && tick(pid);
    let mut ticks: Vec<u32> = vec![0; count];
    // Tarjan's components, without recursion: each is done after every component it reaches, so
    // a component's bound is known from those of the states its edges leave it for.
    let mut index: Vec<u32> = vec![NONE; count];
    let mut low: Vec<u32> = vec![0; count];
    let mut on_stack: Vec<bool> = vec![false; count];
    let mut component: Vec<u32> = vec![NONE; count];
    let mut components: u32 = 0;
    let mut stack: Vec<usize> = Vec::new();
    let mut next_index: u32 = 0;
    let mut path: Vec<(usize, usize)> = Vec::new();
    for start in 0..count {
        if index[start] != NONE || !starts.get(start) || goal.get(start) {
            continue;
        }
        index[start] = next_index;
        low[start] = next_index;
        next_index += 1;
        stack.push(start);
        on_stack[start] = true;
        path.push((start, 0));
        while let Some(&mut (at, ref mut next)) = path.last_mut() {
            let row = edges.row(at)?;
            if let Some(edge) = row.get(*next) {
                *next += 1;
                if goal.get(edge.to) {
                    continue;
                }
                if index[edge.to] == NONE {
                    index[edge.to] = next_index;
                    low[edge.to] = next_index;
                    next_index += 1;
                    stack.push(edge.to);
                    on_stack[edge.to] = true;
                    path.push((edge.to, 0));
                } else if on_stack[edge.to] {
                    low[at] = low[at].min(index[edge.to]);
                }
                continue;
            }
            path.pop();
            if let Some(&(parent, _)) = path.last() {
                low[parent] = low[parent].min(low[at]);
            }
            if low[at] != index[at] {
                continue;
            }
            let mut members = Vec::new();
            loop {
                let member = stack.pop().expect("a component's root is on the stack");
                on_stack[member] = false;
                component[member] = components;
                members.push(member);
                if member == at {
                    break;
                }
            }
            let this = components;
            components += 1;
            let inside = |id: usize| component[id] == this;
            let (mut most, mut endless) = (0u32, false);
            for &member in &members {
                for edge in edges.row(member)?.iter() {
                    let weight = u32::from(tick(member, edge.pid));
                    if goal.get(edge.to) {
                        most = most.max(weight);
                    } else if inside(edge.to) {
                        endless |= weight > 0;
                    } else {
                        let after = ticks[edge.to];
                        endless |= after == ENDLESS;
                        most = most.max(after.saturating_add(weight));
                    }
                }
            }
            let all = if endless { ENDLESS } else { most.min(ENDLESS - 1) };
            members.iter().for_each(|&member| ticks[member] = all);
        }
    }
    Ok(ticks)
}

/// A run from `start` that avoids the goal and lets as many ticks pass as it can, until more than
/// `most` have: each step and its state, and the step the run returns to if it comes round.
pub fn longest_ticks(edges: &Graph, goal: &Flags, ticks: &[u32], start: usize, most: usize, tick: &dyn Fn(u16) -> bool) -> io::Result<Run> {
    let mut seen = std::collections::HashMap::from([(start, 0)]);
    let (mut run, mut passed, mut at) = (Vec::new(), 0usize, start);
    while passed <= most {
        let row = edges.row(at)?;
        let worth = |e: &super::Edge| u64::from(tick(e.pid)) + if goal.get(e.to) { 0 } else { u64::from(ticks[e.to]) };
        let Some(edge) = row.iter().filter(|e| !goal.get(e.to)).max_by_key(|e| (worth(e), tick(e.pid))) else { break };
        passed += usize::from(tick(edge.pid));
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
    fn ticks_count_only_the_idle_steps_and_a_cycle_without_one_is_bounded() {
        // 0 -a-> 1 -a-> 0 (a cycle of work), 1 -tick-> 2 -tick-> 3 (goal), 2 -a-> 2.
        let rows: Vec<Vec<(usize, u16)>> = vec![vec![(1, 0)], vec![(0, 0), (2, 1)], vec![(3, 1), (2, 0)], vec![]];
        let mut graph = Graph::default();
        for (id, row) in rows.iter().enumerate() {
            for &(to, pid) in row {
                graph.push(Edge { to, pid, sender: 0, spurious: false }).unwrap();
            }
            graph.finish_in_memory(id).unwrap();
        }
        graph.seal().unwrap();
        let tick = |pid: u16| pid == 1;
        let ticks = latest_ticks(&graph, &flags(0b0111, 4), &flags(0b1000, 4), &tick, 0).unwrap();
        assert_eq!(&ticks[..3], &[2, 2, 1]);
        // The first step from the initial state is the clock coming to its first statement.
        let ticks = latest_ticks(&graph, &flags(0b0111, 4), &flags(0b1000, 4), &tick, 1).unwrap();
        assert_eq!(&ticks[..3], &[2, 2, 1]);
        // A tick in a cycle that avoids the goal: time may pass for ever.
        let mut graph = Graph::default();
        for (id, row) in [vec![(1usize, 1u16)], vec![(0, 1)]].iter().enumerate() {
            for &(to, pid) in row {
                graph.push(Edge { to, pid, sender: 0, spurious: false }).unwrap();
            }
            graph.finish_in_memory(id).unwrap();
        }
        graph.seal().unwrap();
        let ticks = latest_ticks(&graph, &flags(0b01, 2), &flags(0b00, 2), &tick, 0).unwrap();
        assert_eq!(ticks[0], ENDLESS);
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
