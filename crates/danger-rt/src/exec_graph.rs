//! Weak-memory axiomatic execution-graph engine (GenMC / Herd7 / RC11 style).
//!
//! Represents an execution as a set of events (`Init`, `Load`, `Store`, `Rmw`, `Fence`) together
//! with:
//! - `po`: program order within each thread
//! - `rf`: reads-from (each read reads from exactly one write to the same location)
//! - `co`: coherence order (per-location total order over writes)
//! - `fr`: from-read (derived: `rf^-1 ; co`)
//! - `sw`: synchronizes-with (Release write read by Acquire read, or SeqCst total order)
//! - `hb`: happens-before (`(po ∪ sw)+`)
//!
//! Supports `Rc11`, `X86Tso`, and `Arm64` consistency predicates and enumerates all consistent
//! `(rf, co)` graphs for a bounded multi-threaded event trace.

use std::collections::HashMap;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum MemoryModel {
    X86Tso,
    Arm64,
    Rc11,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum MemOrder {
    Relaxed,
    Acquire,
    Release,
    AcqRel,
    SeqCst,
}

impl MemOrder {
    pub fn acquires(self) -> bool {
        matches!(self, Self::Acquire | Self::AcqRel | Self::SeqCst)
    }

    pub fn releases(self) -> bool {
        matches!(self, Self::Release | Self::AcqRel | Self::SeqCst)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EventKind {
    Init,
    Load,
    Store,
    Rmw,
    Fence,
}

#[derive(Debug, Clone)]
pub struct Event {
    pub id: usize,
    pub thread: usize,
    pub loc: usize,
    pub kind: EventKind,
    pub order: MemOrder,
    pub val: u64,
}

impl Event {
    pub fn is_write(&self) -> bool {
        matches!(
            self.kind,
            EventKind::Init | EventKind::Store | EventKind::Rmw
        )
    }

    pub fn is_read(&self) -> bool {
        matches!(self.kind, EventKind::Load | EventKind::Rmw)
    }
}

/// An execution graph over `events`.
#[derive(Debug, Clone)]
pub struct ExecutionGraph {
    pub events: Vec<Event>,
    /// Maps each read event id -> write event id it reads from.
    pub rf: HashMap<usize, usize>,
    /// Per-location total order of write event ids (oldest -> newest).
    pub co: HashMap<usize, Vec<usize>>,
}

impl ExecutionGraph {
    pub fn new(
        events: Vec<Event>,
        rf: HashMap<usize, usize>,
        co: HashMap<usize, Vec<usize>>,
    ) -> Self {
        Self { events, rf, co }
    }

    /// Returns the value read by event `read_id`.
    pub fn read_val(&self, read_id: usize) -> Option<u64> {
        let w = *self.rf.get(&read_id)?;
        Some(self.events[w].val)
    }

    /// Checks whether this execution graph is consistent under `model`.
    pub fn is_consistent(&self, model: MemoryModel) -> bool {
        let n = self.events.len();
        if !self.is_rmw_atomic() {
            return false;
        }
        let edges = match model {
            MemoryModel::Rc11 => self.rc11_edges(),
            MemoryModel::X86Tso => self.tso_edges(),
            MemoryModel::Arm64 => self.arm64_edges(),
        };
        !has_cycle(n, &edges)
    }

    fn is_rmw_atomic(&self) -> bool {
        for ev in &self.events {
            if ev.kind != EventKind::Rmw {
                continue;
            }
            let Some(&src) = self.rf.get(&ev.id) else {
                return false;
            };
            let Some(order) = self.co.get(&ev.loc) else {
                return false;
            };
            let Some(si) = order.iter().position(|&id| id == src) else {
                return false;
            };
            let Some(ei) = order.iter().position(|&id| id == ev.id) else {
                return false;
            };
            // Immediate successor in co: no intervening write.
            if ei != si + 1 {
                return false;
            }
        }
        true
    }

    fn po_pairs(&self) -> Vec<(usize, usize)> {
        let mut by_thread: HashMap<usize, Vec<usize>> = HashMap::new();
        for ev in &self.events {
            if ev.kind != EventKind::Init {
                by_thread.entry(ev.thread).or_default().push(ev.id);
            }
        }
        let mut pairs = Vec::new();
        for ids in by_thread.values() {
            for i in 0..ids.len() {
                for j in (i + 1)..ids.len() {
                    pairs.push((ids[i], ids[j]));
                }
            }
        }
        pairs
    }

    fn co_edges(&self) -> Vec<(usize, usize)> {
        let mut edges = Vec::new();
        for order in self.co.values() {
            for pair in order.windows(2) {
                edges.push((pair[0], pair[1]));
            }
        }
        edges
    }

    fn fr_edges(&self) -> Vec<(usize, usize)> {
        let mut edges = Vec::new();
        for (&r, &w) in &self.rf {
            let loc = self.events[r].loc;
            if let Some(order) = self.co.get(&loc) {
                if let Some(wi) = order.iter().position(|&id| id == w) {
                    for &later in &order[(wi + 1)..] {
                        edges.push((r, later));
                    }
                }
            }
        }
        edges
    }

    fn rf_edges(&self) -> Vec<(usize, usize)> {
        self.rf.iter().map(|(&r, &w)| (w, r)).collect()
    }

    fn init_edges(&self) -> Vec<(usize, usize)> {
        let mut edges = Vec::new();
        for init in self.events.iter().filter(|e| e.kind == EventKind::Init) {
            for other in self
                .events
                .iter()
                .filter(|e| e.kind != EventKind::Init && e.loc == init.loc)
            {
                edges.push((init.id, other.id));
            }
        }
        edges
    }

    fn sw_edges(&self) -> Vec<(usize, usize)> {
        let mut edges = Vec::new();
        for (&r, &w) in &self.rf {
            let we = &self.events[w];
            let re = &self.events[r];
            if we.order.releases() && re.order.acquires() {
                edges.push((w, r));
            }
        }
        edges
    }

    fn rc11_edges(&self) -> Vec<(usize, usize)> {
        let mut edges = self.init_edges();
        // Per-location po (SC-per-location) + fence/acq/rel/seqcst ordering.
        for (a, b) in self.po_pairs() {
            let ea = &self.events[a];
            let eb = &self.events[b];
            if ea.loc == eb.loc
                || ea.kind == EventKind::Fence
                || eb.kind == EventKind::Fence
                || (ea.is_read() && ea.order.acquires())
                || (eb.is_write() && eb.order.releases())
                || (ea.order == MemOrder::SeqCst && eb.order == MemOrder::SeqCst)
            {
                edges.push((a, b));
            }
        }
        edges.extend(self.sw_edges());
        edges.extend(self.rf_edges());
        edges.extend(self.co_edges());
        edges.extend(self.fr_edges());
        edges
    }

    fn tso_edges(&self) -> Vec<(usize, usize)> {
        let mut edges = self.init_edges();
        for (a, b) in self.po_pairs() {
            let ea = &self.events[a];
            let eb = &self.events[b];
            // TSO preserves everything except Store -> Load on distinct locations without Fence/SeqCst.
            let is_sb = ea.is_write()
                && !ea.is_read()
                && eb.is_read()
                && !eb.is_write()
                && ea.loc != eb.loc;
            let ordered = !is_sb
                || ea.kind == EventKind::Fence
                || eb.kind == EventKind::Fence
                || (ea.order == MemOrder::SeqCst && eb.order == MemOrder::SeqCst);
            if ordered {
                edges.push((a, b));
            }
        }
        edges.extend(self.rf_edges());
        edges.extend(self.co_edges());
        edges.extend(self.fr_edges());
        edges
    }

    fn arm64_edges(&self) -> Vec<(usize, usize)> {
        // ARMv8 ppo: same-location, Acquire load -> *, * -> Release store, Fence, SeqCst.
        self.rc11_edges()
    }
}

/// Enumerates all consistent `(rf, co)` execution graphs for `events` under `model`.
pub fn enumerate_consistent_graphs(events: &[Event], model: MemoryModel) -> Vec<ExecutionGraph> {
    let reads: Vec<usize> = events
        .iter()
        .filter(|e| e.is_read())
        .map(|e| e.id)
        .collect();
    let mut writes_by_loc: HashMap<usize, Vec<usize>> = HashMap::new();
    for ev in events.iter().filter(|e| e.is_write()) {
        writes_by_loc.entry(ev.loc).or_default().push(ev.id);
    }

    // Generate all per-location co permutations keeping Init first.
    let locs: Vec<usize> = writes_by_loc.keys().copied().collect();
    let mut co_choices: Vec<Vec<(usize, Vec<usize>)>> = Vec::new();
    for loc in &locs {
        let ws = &writes_by_loc[loc];
        let inits: Vec<usize> = ws
            .iter()
            .copied()
            .filter(|&id| events[id].kind == EventKind::Init)
            .collect();
        let rest: Vec<usize> = ws
            .iter()
            .copied()
            .filter(|&id| events[id].kind != EventKind::Init)
            .collect();
        let mut perms = Vec::new();
        permute(&rest, 0, &mut |p| {
            let mut full = inits.clone();
            full.extend_from_slice(p);
            perms.push((*loc, full));
        });
        co_choices.push(perms);
    }

    let mut results = Vec::new();
    let mut rf = HashMap::new();
    let mut co = HashMap::new();
    search_co(
        events,
        &reads,
        &writes_by_loc,
        &co_choices,
        0,
        &mut co,
        &mut rf,
        model,
        &mut results,
    );
    results
}

#[allow(clippy::too_many_arguments)]
fn search_co(
    events: &[Event],
    reads: &[usize],
    writes_by_loc: &HashMap<usize, Vec<usize>>,
    co_choices: &[Vec<(usize, Vec<usize>)>],
    idx: usize,
    co: &mut HashMap<usize, Vec<usize>>,
    rf: &mut HashMap<usize, usize>,
    model: MemoryModel,
    out: &mut Vec<ExecutionGraph>,
) {
    if idx == co_choices.len() {
        search_rf(events, reads, writes_by_loc, 0, co, rf, model, out);
        return;
    }
    for (loc, order) in &co_choices[idx] {
        co.insert(*loc, order.clone());
        search_co(
            events,
            reads,
            writes_by_loc,
            co_choices,
            idx + 1,
            co,
            rf,
            model,
            out,
        );
    }
}

#[allow(clippy::too_many_arguments)]
fn search_rf(
    events: &[Event],
    reads: &[usize],
    writes_by_loc: &HashMap<usize, Vec<usize>>,
    idx: usize,
    co: &HashMap<usize, Vec<usize>>,
    rf: &mut HashMap<usize, usize>,
    model: MemoryModel,
    out: &mut Vec<ExecutionGraph>,
) {
    if idx == reads.len() {
        let g = ExecutionGraph::new(events.to_vec(), rf.clone(), co.clone());
        if g.is_consistent(model) {
            out.push(g);
        }
        return;
    }
    let r = reads[idx];
    let loc = events[r].loc;
    if let Some(ws) = writes_by_loc.get(&loc) {
        for &w in ws {
            if w == r {
                continue;
            }
            rf.insert(r, w);
            search_rf(events, reads, writes_by_loc, idx + 1, co, rf, model, out);
        }
    }
}

fn permute<T: Copy>(items: &[T], start: usize, f: &mut impl FnMut(&[T])) {
    let mut buf = items.to_vec();
    permute_inner(&mut buf, start, f);
}

fn permute_inner<T: Copy>(buf: &mut [T], start: usize, f: &mut impl FnMut(&[T])) {
    if start >= buf.len() {
        f(buf);
        return;
    }
    for i in start..buf.len() {
        buf.swap(start, i);
        permute_inner(buf, start + 1, f);
        buf.swap(start, i);
    }
}

fn has_cycle(n: usize, edges: &[(usize, usize)]) -> bool {
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n];
    for &(u, v) in edges {
        if u < n && v < n && u != v {
            adj[u].push(v);
        }
    }
    let mut state = vec![0u8; n]; // 0 = unvisited, 1 = visiting, 2 = done
    for start in 0..n {
        if state[start] == 0 && dfs_cycle(start, &adj, &mut state) {
            return true;
        }
    }
    false
}

fn dfs_cycle(u: usize, adj: &[Vec<usize>], state: &mut [u8]) -> bool {
    state[u] = 1;
    for &v in &adj[u] {
        if state[v] == 1 {
            return true;
        }
        if state[v] == 0 && dfs_cycle(v, adj, state) {
            return true;
        }
    }
    state[u] = 2;
    false
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sb_events(order: MemOrder) -> Vec<Event> {
        // Store Buffering (SB):
        // Init: x=0, y=0
        // T1: x = 1; r1 = y
        // T2: y = 1; r2 = x
        vec![
            Event {
                id: 0,
                thread: 0,
                loc: 0,
                kind: EventKind::Init,
                order: MemOrder::Relaxed,
                val: 0,
            },
            Event {
                id: 1,
                thread: 0,
                loc: 1,
                kind: EventKind::Init,
                order: MemOrder::Relaxed,
                val: 0,
            },
            Event {
                id: 2,
                thread: 1,
                loc: 0,
                kind: EventKind::Store,
                order,
                val: 1,
            },
            Event {
                id: 3,
                thread: 1,
                loc: 1,
                kind: EventKind::Load,
                order,
                val: 0,
            },
            Event {
                id: 4,
                thread: 2,
                loc: 1,
                kind: EventKind::Store,
                order,
                val: 1,
            },
            Event {
                id: 5,
                thread: 2,
                loc: 0,
                kind: EventKind::Load,
                order,
                val: 0,
            },
        ]
    }

    #[test]
    fn sb_weak_outcome_allowed_on_tso_and_arm_but_forbidden_with_seqcst() {
        let relaxed = sb_events(MemOrder::Relaxed);
        let tso_graphs = enumerate_consistent_graphs(&relaxed, MemoryModel::X86Tso);
        let arm_graphs = enumerate_consistent_graphs(&relaxed, MemoryModel::Arm64);
        assert!(tso_graphs
            .iter()
            .any(|g| g.read_val(3) == Some(0) && g.read_val(5) == Some(0)));
        assert!(arm_graphs
            .iter()
            .any(|g| g.read_val(3) == Some(0) && g.read_val(5) == Some(0)));

        let seqcst = sb_events(MemOrder::SeqCst);
        let sc_graphs = enumerate_consistent_graphs(&seqcst, MemoryModel::Rc11);
        assert!(!sc_graphs
            .iter()
            .any(|g| g.read_val(3) == Some(0) && g.read_val(5) == Some(0)));
    }

    #[test]
    fn mp_broken_on_relaxed_arm64_fixed_with_release_acquire() {
        // Message Passing (MP):
        // T1: data = 42; flag = 1
        // T2: r_flag = flag; r_data = data
        let make = |flag_w: MemOrder, flag_r: MemOrder| {
            vec![
                Event {
                    id: 0,
                    thread: 0,
                    loc: 0,
                    kind: EventKind::Init,
                    order: MemOrder::Relaxed,
                    val: 0,
                },
                Event {
                    id: 1,
                    thread: 0,
                    loc: 1,
                    kind: EventKind::Init,
                    order: MemOrder::Relaxed,
                    val: 0,
                },
                Event {
                    id: 2,
                    thread: 1,
                    loc: 0,
                    kind: EventKind::Store,
                    order: MemOrder::Relaxed,
                    val: 42,
                },
                Event {
                    id: 3,
                    thread: 1,
                    loc: 1,
                    kind: EventKind::Store,
                    order: flag_w,
                    val: 1,
                },
                Event {
                    id: 4,
                    thread: 2,
                    loc: 1,
                    kind: EventKind::Load,
                    order: flag_r,
                    val: 0,
                },
                Event {
                    id: 5,
                    thread: 2,
                    loc: 0,
                    kind: EventKind::Load,
                    order: MemOrder::Relaxed,
                    val: 0,
                },
            ]
        };

        let weak = enumerate_consistent_graphs(
            &make(MemOrder::Relaxed, MemOrder::Relaxed),
            MemoryModel::Arm64,
        );
        assert!(weak
            .iter()
            .any(|g| g.read_val(4) == Some(1) && g.read_val(5) == Some(0)));

        let strong = enumerate_consistent_graphs(
            &make(MemOrder::Release, MemOrder::Acquire),
            MemoryModel::Arm64,
        );
        assert!(!strong
            .iter()
            .any(|g| g.read_val(4) == Some(1) && g.read_val(5) == Some(0)));
    }
}
