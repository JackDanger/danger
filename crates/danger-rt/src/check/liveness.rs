//! Fair-cycle, SCC, and pending-set liveness graph algorithms.

use std::collections::{HashMap, HashSet, VecDeque};
use std::io;

use super::graph::{self, Flags, Graph};
use super::{Edge, STRONG_PROCESS};

/// Whether every fair run that reaches `p` reaches `q` from there.
pub(super) fn keeps(graph: &Graph, p: &Flags, q: &Flags, at_rest: bool, fair: u64, outside: &HashSet<usize>) -> io::Result<bool> {
    let pending = graph.pending(p, q, None)?;
    if !at_rest {
        for id in (0..graph.len()).filter(|id| pending.get(*id) && !outside.contains(id)) {
            if graph.stops(id, fair)? {
                return Ok(false);
            }
        }
    }
    Ok(graph.fair_component(fair, &|id| pending.get(id), None)?.is_none())
}

/// A graph of fewer states is looked through by one thread, but for tests of what several find.
pub(super) const ALONE: usize = if cfg!(test) { 1 } else { 50_000 };

pub(super) type Component = (Vec<usize>, HashSet<usize>);


pub(super) fn bits(mask: u64) -> impl Iterator<Item = usize> {
    (0..64).filter(move |pid| mask & 1 << pid != 0)
}

impl Graph {
    /// The processes to make weakly and strongly fair so that no fair behavior stays `inside`, with
    /// none that could be left out. `None` if no fairness does it.
    pub(super) fn fairness_that_settles(
        &self, fair: u64, inside: &dyn Fn(usize) -> bool, required: Option<&dyn Fn(usize) -> bool>,
    ) -> io::Result<Option<(u64, u64)>> {
        let (mut weak, mut strong) = (0u64, 0u64);
        while let Some((component, members)) = self.fair_component_with(fair | weak | strong, strong, inside, required)? {
            let (mut able, mut always, mut moving) = (0u64, !0u64, 0u64);
            for &s in &component {
                let row = self.row(s)?;
                able |= row.offers();
                always &= row.offers();
                moving |= row.iter().filter(|e| !e.spurious && members.contains(&e.to)).fold(0, |mask, e| mask | 1 << e.pid);
            }
            let waiting = able & !moving;
            let (more_weak, more_strong) = (waiting & always & !fair & !weak, waiting & !always & !strong);
            if more_weak | more_strong == 0 {
                return Ok(None);
            }
            weak |= more_weak;
            strong |= more_strong;
        }
        weak &= !strong;
        for pid in bits(weak | strong) {
            let (w, s) = (weak & !(1 << pid), strong & !(1 << pid));
            if self.fair_component_with(fair | w | s, s, inside, required)?.is_none() {
                (weak, strong) = (w, s);
            }
        }
        Ok(Some((weak, strong)))
    }

    pub(super) fn fair_component(
        &self, fair: u64, inside: &dyn Fn(usize) -> bool, required: Option<&dyn Fn(usize) -> bool>,
    ) -> io::Result<Option<Component>> {
        self.fair_component_with(fair, 0, inside, required)
    }

    /// Finds a strongly connected set of `inside` states that a fair behavior can stay in forever:
    /// weak fairness for each fair process, and strong fairness for receiving from each sender.
    /// Streett-style: a component that starves some receive action loses the states where that
    /// action is enabled, and what remains is searched again. The processes in `strong` are strongly
    /// fair here even if the model does not say so.
    pub(super) fn fair_component_with(
        &self, fair: u64, strong: u64, inside: &dyn Fn(usize) -> bool, required: Option<&dyn Fn(usize) -> bool>,
    ) -> io::Result<Option<Component>> {
        // Removing vertices cannot join two different components. Search
        // their remainders together in the next pass, freeing the previous
        // traversal and never recursing on the process stack.
        let mut remaining: Option<Flags> = None;
        let mut members = Flags::none(self.len())?;
        let action_of = |edge: Edge| {
            let process = !edge.spurious && strong & 1 << edge.pid != 0;
            edge.strong_action().or(process.then_some((edge.pid, STRONG_PROCESS)))
        };
        loop {
            let keep = |id| remaining.as_ref().map_or_else(|| inside(id), |set| set.get(id));
            let mut rest = Flags::none(self.len())?;
            let mut components = graph::Components::new(self, &keep);
            while let Some(component) = components.next_cycle()? {
                if required.is_some_and(|r| !component.iter().any(|&s| r(s))) {
                    continue;
                }
                component.iter().for_each(|&s| members.include(s));
                let mut stepped = 0u64;
                let mut sometimes_disabled = 0u64;
                let mut taken: HashSet<(u16, u16)> = HashSet::new();
                let mut offered: HashSet<(u16, u16)> = HashSet::new();
                for &s in &component {
                    let row = self.row(s)?;
                    sometimes_disabled |= !row.enabled();
                    for edge in row.iter() {
                        if edge.spurious {
                            continue;
                        }
                        if let Some(action) = action_of(edge) {
                            offered.insert(action);
                        }
                        if members.get(edge.to) {
                            stepped |= 1 << edge.pid;
                            if let Some(action) = action_of(edge) {
                                taken.insert(action);
                            }
                        }
                    }
                }
                component.iter().for_each(|&s| members.exclude(s));
                if stepped == 0 {
                    continue;
                }
                if fair & !(stepped | sometimes_disabled) != 0 {
                    continue;
                }
                let starved: HashSet<(u16, u16)> = offered.difference(&taken).copied().collect();
                // A run that stays here and comes back to `p` of a component's promise never
                // reaching its `q` is no run of the real system: it may stay only where `p` is false.
                let assumed = self.assumed();
                let broken: Vec<&(Flags, Flags)> = assumed.iter()
                    .filter(|(p, q)| component.iter().any(|&s| p.get(s)) && !component.iter().any(|&s| q.get(s)))
                    .collect();
                if starved.is_empty() && broken.is_empty() {
                    let members = component.iter().copied().collect();
                    return Ok(Some((component, members)));
                }
                for &s in &component {
                    let offers_starved = !starved.is_empty() && self.row(s)?.iter()
                        .filter_map(action_of)
                        .any(|action| starved.contains(&action));
                    if !offers_starved && !broken.iter().any(|(p, _)| p.get(s)) {
                        rest.include(s);
                    }
                }
            }
            if !rest.any() {
                return Ok(None);
            }
            remaining = Some(rest);
        }
    }
}

pub(super) fn fair_cycle(edges: &Graph, entry: usize, members: &HashSet<usize>, fair: u64) -> io::Result<Vec<(usize, u16)>> {
    let shortest = |from: usize, goal: &dyn Fn(Edge) -> bool| -> io::Result<Vec<(usize, u16)>> {
        let mut parent: HashMap<usize, (usize, u16)> = HashMap::new();
        let mut queue = VecDeque::from([from]);
        let mut seen = HashSet::from([from]);
        while let Some(at) = queue.pop_front() {
            for edge in edges.row(at)?.iter() {
                if !members.contains(&edge.to) || edge.spurious {
                    continue;
                }
                if goal(edge) {
                    let mut path = vec![(edge.to, edge.pid)];
                    let mut cursor = at;
                    while cursor != from {
                        let (before, pid) = parent[&cursor];
                        path.push((cursor, pid));
                        cursor = before;
                    }
                    path.reverse();
                    return Ok(path);
                }
                if seen.insert(edge.to) {
                    parent.insert(edge.to, (at, edge.pid));
                    queue.push_back(edge.to);
                }
            }
        }
        Err(io::Error::other("no path between states of a liveness cycle"))
    };
    let mut labels = HashSet::new();
    let mut missing = fair;
    for &s in members {
        for e in edges.row(s)?.iter() {
            if members.contains(&e.to) && !e.spurious {
                labels.insert((e.pid, e.sender));
                missing &= !(1 << e.pid);
            }
        }
    }
    let mut labels: Vec<_> = labels.into_iter().collect();
    labels.sort_unstable();
    let mut cycle = Vec::new();
    let mut at = entry;
    for (pid, sender) in labels {
        let leg = shortest(at, &|e: Edge| e.pid == pid && e.sender == sender)?;
        if let Some(&(end, _)) = leg.last() {
            at = end;
        }
        cycle.extend(leg);
    }
    // A loop through `p` of a component's promise passes its `q` too, as every real run does.
    for (p, q) in edges.assumed().iter() {
        if members.iter().any(|&s| p.get(s)) {
            if let Some(&goal) = members.iter().filter(|&&s| q.get(s)).min() {
                if at != goal && !cycle.iter().any(|&(s, _)| q.get(s)) {
                    cycle.extend(shortest(at, &|e: Edge| e.to == goal)?);
                    at = goal;
                }
            }
        }
    }
    // Weak fairness also admits an unstepped process if it is disabled
    // somewhere on the loop. Visit a witness for each such process.
    missing &= edges.row(entry)?.enabled();
    for &s in members {
        if missing == 0 {
            break;
        }
        let enabled = edges.row(s)?.enabled();
        if missing & !enabled != 0 {
            if at != s {
                cycle.extend(shortest(at, &|e: Edge| e.to == s)?);
                at = s;
            }
            missing &= enabled;
        }
    }
    if missing != 0 {
        return Err(io::Error::other("missing fairness witness for a liveness cycle"));
    }
    if at != entry {
        cycle.extend(shortest(at, &|e: Edge| e.to == entry)?);
    }
    Ok(cycle)
}
