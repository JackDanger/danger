//! A row is all the transitions of one state, in exploration order.
//! State numbers are dequeued in order, so offsets never change after
//! a page is sealed. Consecutive equal rows share a representation.
//! The reserved ROOT marker denotes the next discovery number in a row.
//! This makes a long chain one run per page without constraining its length.

use super::{Edge, History, NO_SENDER, ROOT, history};
use std::cell::RefCell;
use std::collections::VecDeque;
use std::fs::File;
use std::io;
use std::mem::size_of;
use std::rc::Rc;

const PAGE: usize = 2048;
const EDGE_BYTES: usize = 13;

// Truth values are dense in discovery order, independent of the number
// of edges or of the maximum numeric value a state may contain.
#[derive(Clone, Default)]
pub(super) struct Flags {
    words: Vec<u64>,
    count: usize,
}

impl Flags {
    pub fn push(&mut self, value: bool) {
        if self.count.is_multiple_of(64) {
            self.words.push(0);
        }
        if value {
            self.words[self.count / 64] |= 1 << (self.count % 64);
        }
        self.count += 1;
    }

    pub fn get(&self, i: usize) -> bool {
        debug_assert!(i < self.count);
        self.words[i / 64] & (1 << (i % 64)) != 0
    }
}

#[derive(Default)]
struct Page {
    // First state (relative to page start), first edge.
    runs: Vec<(usize, usize)>,
    edges: Vec<Edge>,
}

fn invalid() -> io::Error {
    io::Error::other("invalid page in the liveness graph")
}

impl Page {
    fn push(&mut self, state: usize, edges: &[Edge]) -> io::Result<()> {
        if self.runs.last().is_some_and(|&(_, first)| self.edges[first..] == *edges) {
            return Ok(());
        }
        self.runs.try_reserve(1).map_err(io::Error::other)?;
        self.edges.try_reserve(edges.len()).map_err(io::Error::other)?;
        self.runs.push((state % PAGE, self.edges.len()));
        self.edges.extend_from_slice(edges);
        Ok(())
    }

    fn bytes(&self) -> usize {
        self.runs.capacity() * size_of::<(usize, usize)>() + self.edges.capacity() * size_of::<Edge>()
    }

    fn encode(&self, out: &mut Vec<u8>) -> io::Result<()> {
        let extra = self.edges.len().checked_mul(EDGE_BYTES)
            .and_then(|n| n.checked_add(2 + self.runs.len() * 10)).ok_or_else(invalid)?;
        out.try_reserve(extra).map_err(io::Error::other)?;
        out.extend_from_slice(&(self.runs.len() as u16).to_le_bytes());
        for &(row, start) in &self.runs {
            out.extend_from_slice(&(row as u16).to_le_bytes());
            out.extend_from_slice(&(start as u64).to_le_bytes());
        }
        for edge in &self.edges {
            out.extend_from_slice(&(edge.to as u64).to_le_bytes());
            out.extend_from_slice(&edge.pid.to_le_bytes());
            out.extend_from_slice(&edge.sender.to_le_bytes());
            out.push(u8::from(edge.spurious));
        }
        Ok(())
    }

    fn decode(bytes: &[u8], count: usize) -> io::Result<Self> {
        let (n, rest) = bytes.split_first_chunk::<2>().ok_or_else(invalid)?;
        let runs = usize::from(u16::from_le_bytes(*n));
        if !(1..=PAGE).contains(&runs) {
            return Err(invalid());
        }
        let (table, data) = rest.split_at_checked(runs * 10).ok_or_else(invalid)?;
        let (records, trailing) = data.as_chunks::<EDGE_BYTES>();
        if !trailing.is_empty() {
            return Err(invalid());
        }
        let mut page = Self::default();
        page.runs.try_reserve_exact(runs).map_err(io::Error::other)?;
        page.edges.try_reserve_exact(records.len()).map_err(io::Error::other)?;
        for entry in table.as_chunks::<10>().0 {
            let row = u16::from_le_bytes([entry[0], entry[1]]) as usize;
            let off = u64::from_le_bytes(entry[2..].try_into().unwrap());
            let start = usize::try_from(off).map_err(|_| invalid())?;
            if row >= PAGE || start > records.len()
                || page.runs.last().is_some_and(|&(last, prev)| last >= row || prev > start)
            {
                return Err(invalid());
            }
            page.runs.push((row, start));
        }
        if page.runs[0] != (0, 0) {
            return Err(invalid());
        }
        for e in records {
            let word = u64::from_le_bytes(e[..8].try_into().unwrap());
            let to = usize::try_from(word).map_err(|_| invalid())?;
            let pid = u16::from_le_bytes([e[8], e[9]]);
            let sender = u16::from_le_bytes([e[10], e[11]]);
            if (to != ROOT && to >= count) || pid >= 64 || e[12] > 1 {
                return Err(invalid());
            }
            page.edges.push(Edge { to, pid, sender, spurious: e[12] != 0 });
        }
        Ok(page)
    }
}

pub(super) struct Row {
    page: Rc<Page>,
    id: usize,
    first: usize,
    end: usize,
}

impl Row {
    fn resolve(&self, mut edge: Edge) -> Edge {
        if edge.to == ROOT {
            edge.to = self.id + 1;
        }
        edge
    }

    pub fn get(&self, i: usize) -> Option<Edge> {
        self.page.edges[self.first..self.end].get(i).map(|&e| self.resolve(e))
    }

    pub fn iter(&self) -> impl Iterator<Item = Edge> + '_ {
        self.page.edges[self.first..self.end].iter().map(|&e| self.resolve(e))
    }

    pub fn enabled(&self) -> u64 {
        self.iter().fold(0, |mask, e| mask | (1 << e.pid))
    }

    pub fn permits_stutter(&self, fair: u64) -> bool {
        self.iter().all(|e| fair & (1 << e.pid) == 0 && e.sender == NO_SENDER)
    }
}

/// A prefix of immutable pages on disk and a tail in memory. Only complete
/// pages are written. No graph read occurs until the last state is expanded.
#[derive(Default)]
pub(super) struct Graph {
    count: usize,
    back_edge: bool,
    current: Page,
    pending: Vec<Edge>,
    hot: Vec<Rc<Page>>,
    resident: usize,
    disk: Option<File>,
    index: Vec<(u64, usize)>,
    cache: RefCell<VecDeque<(usize, Rc<Page>)>>,
}

impl Graph {
    pub fn len(&self) -> usize {
        self.count
    }

    pub fn all_forward(&self) -> bool {
        !self.back_edge
    }

    pub fn push(&mut self, mut edge: Edge) -> io::Result<()> {
        self.back_edge |= !edge.spurious && edge.to <= self.count;
        if edge.to == self.count + 1 {
            edge.to = ROOT;
        }
        self.pending.try_reserve(1).map_err(io::Error::other)?;
        self.pending.push(edge);
        Ok(())
    }

    pub fn no_strong_action(&self) -> bool {
        self.pending.iter().all(|e| e.sender == NO_SENDER)
    }

    pub fn finish(&mut self, state: usize, history: &mut History) -> io::Result<()> {
        debug_assert_eq!(self.count, state);
        self.current.push(state, &self.pending)?;
        self.pending.clear();
        self.count += 1;
        if self.count.is_multiple_of(PAGE) {
            self.seal();
            if self.resident >= history.snapshot_bytes() / 2 {
                self.spill(history)?;
            }
        }
        Ok(())
    }

    pub fn seal(&mut self) {
        if !self.current.runs.is_empty() {
            self.resident += self.current.bytes();
            self.hot.push(Rc::new(std::mem::take(&mut self.current)));
        }
    }

    fn spill(&mut self, history: &mut History) -> io::Result<()> {
        let mut data = Vec::new();
        let base = self.index.len();
        for page in self.hot.drain(..) {
            let at = data.len();
            page.encode(&mut data)?;
            self.index.push((at as u64, data.len() - at));
        }
        let start = history.append_graph(&mut self.disk, &data)?;
        for (off, _) in &mut self.index[base..] {
            *off += start;
        }
        self.resident = 0;
        Ok(())
    }

    fn page(&self, index: usize) -> io::Result<Rc<Page>> {
        if index >= self.index.len() {
            return self.hot.get(index - self.index.len()).cloned().ok_or_else(invalid);
        }
        let mut cache = self.cache.borrow_mut();
        if let Some((_, page)) = cache.iter().find(|(i, _)| *i == index) {
            return Ok(Rc::clone(page));
        }
        let (off, size) = self.index[index];
        let mut data = Vec::new();
        data.try_reserve_exact(size).map_err(io::Error::other)?;
        data.resize(size, 0);
        history::read_at(self.disk.as_ref().ok_or_else(invalid)?, &mut data, off)?;
        let page = Rc::new(Page::decode(&data, self.count)?);
        if cache.len() == 8 {
            cache.pop_back();
        }
        cache.push_front((index, Rc::clone(&page)));
        Ok(page)
    }

    pub fn row(&self, id: usize) -> io::Result<Row> {
        if id >= self.count {
            return Err(invalid());
        }
        let page = self.page(id / PAGE)?;
        let end = page.runs.partition_point(|&(first, _)| first <= id % PAGE);
        let first = page.runs[end - 1].1;
        let end = page.runs.get(end).map_or(page.edges.len(), |&(_, off)| off);
        if id + 1 == self.count && page.edges[first..end].iter().any(|e| e.to == ROOT) {
            return Err(invalid());
        }
        Ok(Row { page, id, first, end })
    }
}

/// Iterative Tarjan traversal. Emit one cyclic component at a time.
/// ROOT in low means the vertex is no longer on the active stack.
/// Skip acyclic singletons without allocating a vector for each.
pub(super) struct Components<'a> {
    graph: &'a Graph,
    inside: &'a [bool],
    root: usize,
    counter: usize,
    index: Vec<usize>,
    low: Vec<usize>,
    stack: Vec<usize>,
    work: Vec<(usize, usize)>,
}

impl<'a> Components<'a> {
    pub fn new(graph: &'a Graph, inside: &'a [bool]) -> Self {
        debug_assert_eq!(graph.len(), inside.len());
        Self {
            graph, inside, root: 0, counter: 0,
            index: vec![ROOT; inside.len()], low: vec![ROOT; inside.len()],
            stack: Vec::new(), work: Vec::new(),
        }
    }

    fn visit(&mut self, id: usize) {
        self.index[id] = self.counter;
        self.low[id] = self.counter;
        self.counter += 1;
        self.stack.push(id);
        self.work.push((id, 0));
    }

    pub fn next_cycle(&mut self) -> io::Result<Option<Vec<usize>>> {
        loop {
            if self.work.is_empty() {
                while self.root < self.inside.len() && (!self.inside[self.root] || self.index[self.root] != ROOT) {
                    self.root += 1;
                }
                if self.root == self.inside.len() {
                    return Ok(None);
                }
                self.visit(self.root);
            }
            let (v, next) = *self.work.last().unwrap();
            let row = self.graph.row(v)?;
            if let Some(edge) = row.get(next) {
                self.work.last_mut().unwrap().1 += 1;
                let w = edge.to;
                if !self.inside[w] || edge.spurious {
                    continue;
                }
                if self.index[w] == ROOT {
                    self.visit(w);
                } else if self.low[w] != ROOT {
                    self.low[v] = self.low[v].min(self.index[w]);
                }
                continue;
            }
            self.work.pop();
            if let Some(&(parent, _)) = self.work.last() {
                self.low[parent] = self.low[parent].min(self.low[v]);
            }
            if self.low[v] != self.index[v] {
                continue;
            }
            if self.stack.last() == Some(&v) && !row.iter().any(|e| e.to == v && !e.spurious) {
                self.stack.pop();
                self.low[v] = ROOT;
                continue;
            }
            let mut component = Vec::new();
            loop {
                let w = self.stack.pop().unwrap();
                self.low[w] = ROOT;
                component.push(w);
                if w == v {
                    return Ok(Some(component));
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn edge(to: usize, pid: u16) -> Edge {
        Edge { to, pid, sender: NO_SENDER, spurious: false }
    }

    fn graph_of(rows: &[Vec<Edge>]) -> Graph {
        let mut graph = Graph::default();
        let mut history = History::with_test_disk(32, u64::MAX);
        for (i, row) in rows.iter().enumerate() {
            for &e in row {
                graph.push(e).unwrap();
            }
            graph.finish(i, &mut history).unwrap();
        }
        graph.seal();
        graph
    }

    #[test]
    fn forward_chain_compresses_and_reconstructs_every_successor() {
        let n = PAGE * 3 + 11;
        let mut graph = Graph::default();
        let mut history = History::with_settings(4096, Default::default(), 0);
        let mut flags = Flags::default();
        for id in 0..n {
            if id + 1 < n {
                graph.push(edge(id + 1, 63)).unwrap();
            }
            flags.push(id.is_multiple_of(3));
            graph.finish(id, &mut history).unwrap();
        }
        graph.seal();
        assert!(graph.all_forward());
        assert_eq!(graph.hot.iter().map(|p| p.edges.len()).sum::<usize>(), 4);
        for id in 0..n {
            assert_eq!(flags.get(id), id.is_multiple_of(3));
            let row = graph.row(id).unwrap();
            assert_eq!(row.get(0), (id + 1 < n).then(|| edge(id + 1, 63)));
            assert_eq!(row.permits_stutter(1 << 63), id + 1 == n);
        }
    }

    #[test]
    fn spilled_rows_keep_order_labels_and_spurious_edges() {
        let n = PAGE * 10 + 9;
        let rows: Vec<_> = (0..n).map(|i| {
            if i % 3 == 0 {
                vec![]
            } else {
                vec![edge((i + 1) % n, 5), Edge {
                    to: i / 2, pid: (i % 64) as u16, sender: (i % 41) as u16, spurious: i % 2 == 0,
                }]
            }
        }).collect();
        let graph = graph_of(&rows);
        assert!(!graph.all_forward());
        assert_eq!(graph.index.len(), 10);
        for i in (0..n).rev() {
            assert_eq!(graph.row(i).unwrap().iter().collect::<Vec<_>>(), rows[i]);
        }
        graph.disk.as_ref().unwrap().set_len(0).unwrap();
        graph.cache.borrow_mut().clear();
        assert!(graph.row(0).is_err());
        let all = vec![true; n];
        assert!(Components::new(&graph, &all).next_cycle().is_err());
    }

    #[test]
    fn graph_spill_respects_shared_limit_and_is_mandatory() {
        let mut history = History::with_test_disk(2, 2 * 33 + 1);
        for i in 0usize..5 {
            history.push(0, i.wrapping_sub(1), 0, 0).unwrap();
        }
        let mut graph = Graph::default();
        for id in 0..PAGE - 1 {
            graph.push(edge(id + 1, 0)).unwrap();
            graph.finish(id, &mut history).unwrap();
        }
        let error = graph.finish(PAGE - 1, &mut history).unwrap_err();
        assert!(error.to_string().contains("DANGER_STATE_DISK_MB"));
    }

    #[test]
    fn tarjan_matches_all_three_vertex_graphs_and_subsets() {
        for bits in 0..512 {
            let mut rows = vec![Vec::new(); 3];
            for (i, row) in rows.iter_mut().enumerate() {
                for j in 0..3 {
                    if bits & (1 << (3 * i + j)) != 0 {
                        row.push(edge(j, 0));
                    }
                }
                row.push(Edge { spurious: true, ..edge(i, 1) });
            }
            let graph = graph_of(&rows);
            for subset in 0..8 {
                let inside: Vec<_> = (0..3).map(|i| subset & (1 << i) != 0).collect();
                let mut reachable = [[false; 3]; 3];
                for i in 0..3 {
                    for j in 0..3 {
                        reachable[i][j] = inside[i] && inside[j] && bits & (1 << (3 * i + j)) != 0;
                    }
                }
                for k in 0..3 {
                    for i in 0..3 {
                        for j in 0..3 {
                            reachable[i][j] |= reachable[i][k] && reachable[k][j];
                        }
                    }
                }
                let mut components = Components::new(&graph, &inside);
                let mut labels = [None; 3];
                while let Some(group) = components.next_cycle().unwrap() {
                    for &i in &group {
                        assert!(labels[i].replace(group[0]).is_none());
                    }
                }
                for i in 0..3 {
                    for j in 0..3 {
                        assert_eq!(labels[i].is_some() && labels[i] == labels[j],
                                   reachable[i][j] && reachable[j][i], "{bits} {subset} {i} {j}");
                    }
                }
            }
        }
    }

    #[test]
    fn printed_fair_cycle_visits_a_disabling_state() {
        // A self-loop at 0 has the only internal action label but leaves
        // process 1 continuously enabled. Visiting 1 disables process 1.
        let graph = graph_of(&[
            vec![edge(0, 0), edge(1, 0), edge(2, 1)],
            vec![edge(0, 0)],
            vec![],
        ]);
        let cycle = super::super::fair_cycle(&graph, 0, &[0, 1].into_iter().collect(), 3).unwrap();
        assert!(cycle.contains(&(1, 0)));
        assert_eq!(cycle.last(), Some(&(0, 0)));
    }
}
