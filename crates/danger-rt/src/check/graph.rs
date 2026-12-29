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
use std::ops::Range;
use std::sync::Arc;

const PAGE: usize = 2048;
const EDGE_BYTES: usize = 13;
/// Pages read back that stay whatever their size.
const FEWEST: usize = 8;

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

    /// `count` flags that are all off.
    pub fn none(count: usize) -> io::Result<Self> {
        let mut words = Vec::new();
        words.try_reserve_exact(count.div_ceil(64)).map_err(io::Error::other)?;
        words.resize(count.div_ceil(64), 0);
        Ok(Self { words, count })
    }

    fn without(&self, goal: &Self) -> io::Result<Self> {
        debug_assert_eq!(self.count, goal.count);
        let mut words = Vec::new();
        words.try_reserve_exact(self.words.len()).map_err(io::Error::other)?;
        words.extend(self.words.iter().zip(&goal.words).map(|(p, q)| p & !q));
        Ok(Self { words, count: self.count })
    }

    pub fn include(&mut self, i: usize) {
        debug_assert!(i < self.count);
        self.words[i / 64] |= 1 << (i % 64);
    }

    pub fn exclude(&mut self, i: usize) {
        debug_assert!(i < self.count);
        self.words[i / 64] &= !(1 << (i % 64));
    }

    pub fn any(&self) -> bool {
        self.words.iter().any(|&word| word != 0)
    }

    pub fn count_without(&self, goal: &Self) -> usize {
        debug_assert_eq!(self.count, goal.count);
        self.words.iter().zip(&goal.words).map(|(p, q)| (p & !q).count_ones() as usize).sum()
    }

    pub fn get(&self, i: usize) -> bool {
        debug_assert!(i < self.count);
        self.words[i / 64] & (1 << (i % 64)) != 0
    }
}

/// Progress certificates for all leads-to goals. Rows arrive in increasing
/// state order, so the largest target of earlier non-spurious steps tells
/// us whether any step can cross a state without visiting it.
pub(super) struct GoalCuts {
    furthest: usize,
    goals: Vec<Cut>,
}

#[derive(Clone, Default)]
struct Cut {
    // Zero is harmless before the first cut, since no target is below it.
    latest: usize,
    missed: bool,
}

impl GoalCuts {
    pub fn new(count: usize) -> Self {
        Self { furthest: 0, goals: vec![Cut::default(); count] }
    }

    pub fn begin_row(&mut self, id: usize, goals: &[Flags]) {
        if self.furthest <= id {
            for (cut, q) in self.goals.iter_mut().zip(goals) {
                if q.get(id) {
                    cut.latest = id;
                }
            }
        }
    }

    pub fn observe(&mut self, from: usize, edge: Edge, goals: &[Flags]) {
        if edge.spurious {
            return;
        }
        if edge.to > from {
            self.furthest = self.furthest.max(edge.to);
            return;
        }
        for (cut, q) in self.goals.iter_mut().zip(goals) {
            // A cycle using this return must get back to its source.
            // From strictly below a cut, reaching or passing the cut
            // requires a visit to the goal. Either endpoint also suffices.
            if edge.to >= cut.latest && !q.get(from) && !q.get(edge.to) {
                cut.missed = true;
            }
        }
    }

    pub fn covers_returns(&self, property: usize) -> bool {
        !self.goals[property].missed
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
    page: Arc<Page>,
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

    /// The processes with a step that is not only a spurious failure.
    pub fn offers(&self) -> u64 {
        self.iter().filter(|e| !e.spurious).fold(0, |mask, e| mask | (1 << e.pid))
    }

    pub fn permits_stutter(&self, fair: u64) -> bool {
        self.iter().all(|e| fair & (1 << e.pid) == 0 && e.sender == NO_SENDER)
    }
}

/// Pages read back from disk, the first read the first to go. A walk of the graph depth first comes
/// back to a page many times, so they take as much memory as the pages that wait to be written.
#[derive(Default)]
struct Cache {
    /// By the page's number, once any was read.
    pages: Vec<Option<Arc<Page>>>,
    order: VecDeque<usize>,
    bytes: usize,
    most: usize,
}

impl Cache {
    fn keep(&mut self, index: usize, page: &Arc<Page>) {
        if self.pages.len() <= index {
            self.pages.resize(index + 1, None);
        }
        self.bytes += page.bytes();
        while self.bytes > self.most && self.order.len() >= FEWEST {
            let first = self.order.pop_front().expect("a page to forget");
            self.bytes -= self.pages[first].take().map_or(0, |page| page.bytes());
        }
        self.pages[index] = Some(Arc::clone(page));
        self.order.push_back(index);
    }
}

/// A prefix of immutable pages on disk and a tail in memory. Only complete
/// pages are written. No graph read occurs until the last state is expanded.
#[derive(Default)]
pub(super) struct Graph {
    count: usize,
    // Each non-spurious edge t <- s with t <= s covers [t, s].
    // Store their union, also coalescing intervals on the same page.
    regions: Vec<Range<usize>>,
    current: Page,
    pending: Vec<Edge>,
    hot: Vec<Arc<Page>>,
    resident: usize,
    disk: Option<File>,
    index: Vec<(u64, usize)>,
    cache: RefCell<Cache>,
}

impl Graph {
    /// The same finished graph for another thread, which reads pages back for itself. `among` threads
    /// have the room for those that one has.
    pub fn shared(&self, among: usize) -> io::Result<Self> {
        debug_assert!(self.pending.is_empty() && self.current.runs.is_empty());
        let most = self.cache.borrow().most / among;
        Ok(Self {
            count: self.count,
            regions: self.regions.clone(),
            hot: self.hot.clone(),
            resident: self.resident,
            disk: self.disk.as_ref().map(File::try_clone).transpose()?,
            index: self.index.clone(),
            cache: RefCell::new(Cache { most, ..Cache::default() }),
            ..Self::default()
        })
    }

    pub fn len(&self) -> usize {
        self.count
    }

    /// Reachable from a trigger without passing through the goal. Stream
    /// the initial layer in discovery order rather than enqueuing it.
    /// Record predecessors only if a violation needs a witness.
    pub fn pending(
        &self, p: &Flags, q: &Flags, parents: Option<&mut [usize]>,
    ) -> io::Result<Flags> {
        let mut pending = p.without(q)?;
        if p.words.iter().zip(&q.words).map(|(p, q)| (p | q).count_ones() as usize).sum::<usize>() == self.count {
            return Ok(pending);
        }
        let mut parents = parents;
        let mut triggers = (0..self.count).filter(|&id| p.get(id) && !q.get(id));
        let mut queue = VecDeque::new();
        while let Some(at) = triggers.next().or_else(|| queue.pop_front()) {
            for edge in self.row(at)?.iter() {
                let to = edge.to;
                if !q.get(to) && !pending.get(to) {
                    pending.include(to);
                    if let Some(ref mut prev) = parents {
                        prev[to] = at;
                    }
                    queue.try_reserve(1).map_err(io::Error::other)?;
                    queue.push_back(to);
                }
            }
        }
        Ok(pending)
    }

    pub fn cycle_goals_hold(&self, goal: &Flags) -> bool {
        self.regions.iter().all(|range| range.clone().all(|id| goal.get(id)))
    }

    pub fn push(&mut self, mut edge: Edge) -> io::Result<()> {
        if !edge.spurious && edge.to <= self.count {
            // Sources arrive in increasing order. The new interval can
            // only overlap a suffix. No more than one start per page.
            let mut start = edge.to;
            while self.regions.last().is_some_and(|r| (r.end - 1) / PAGE >= start / PAGE) {
                start = start.min(self.regions.pop().unwrap().start);
            }
            self.regions.try_reserve(1).map_err(io::Error::other)?;
            self.regions.push(start..self.count + 1);
        }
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

    /// `finish` for a graph small enough to keep in memory.
    pub fn finish_in_memory(&mut self, state: usize) -> io::Result<()> {
        debug_assert_eq!(self.count, state);
        self.current.push(state, &self.pending)?;
        self.pending.clear();
        self.count += 1;
        if self.count.is_multiple_of(PAGE) {
            self.seal();
        }
        Ok(())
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
            self.hot.push(Arc::new(std::mem::take(&mut self.current)));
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
        self.cache.get_mut().most = history.snapshot_bytes() / 2;
        Ok(())
    }

    fn page(&self, index: usize) -> io::Result<Arc<Page>> {
        if index >= self.index.len() {
            return self.hot.get(index - self.index.len()).cloned().ok_or_else(invalid);
        }
        if let Some(Some(page)) = self.cache.borrow().pages.get(index) {
            return Ok(Arc::clone(page));
        }
        let (off, size) = self.index[index];
        let mut data = Vec::new();
        data.try_reserve_exact(size).map_err(io::Error::other)?;
        data.resize(size, 0);
        history::read_at(self.disk.as_ref().ok_or_else(invalid)?, &mut data, off)?;
        let page = Arc::new(Page::decode(&data, self.count)?);
        // Only full pages can spill. Validate the last row once per
        // load, never once per outgoing edge during traversal.
        if (index + 1) * PAGE == self.count {
            let first = page.runs.last().ok_or_else(invalid)?.1;
            if page.edges[first..].iter().any(|e| e.to == ROOT) {
                return Err(invalid());
            }
        }
        self.cache.borrow_mut().keep(index, &page);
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
        Ok(Row { page, id, first, end })
    }
}

/// Iterative Tarjan traversal. Emit one cyclic component at a time.
/// ROOT in low means the vertex is no longer on the active stack.
/// Skip acyclic singletons without allocating a vector for each.
pub(super) struct Components<'a> {
    graph: &'a Graph,
    inside: &'a dyn Fn(usize) -> bool,
    regions: std::slice::Iter<'a, Range<usize>>,
    region: Range<usize>,
    root: usize,
    counter: usize,
    index: Vec<usize>,
    low: Vec<usize>,
    stack: Vec<usize>,
    work: Vec<(usize, usize)>,
}

impl<'a> Components<'a> {
    pub fn new(graph: &'a Graph, inside: &'a dyn Fn(usize) -> bool) -> Self {
        Self {
            graph, inside, regions: graph.regions.iter(), region: 0..0,
            root: 0, counter: 0, index: Vec::new(), low: Vec::new(),
            stack: Vec::new(), work: Vec::new(),
        }
    }

    // A cut between regions cannot be crossed from right to left.
    // Thus no cycle can use two regions. Reuse just the largest
    // region's scratch space and skip any acyclic prefix or suffix.
    fn start_region(&mut self, range: Range<usize>) -> io::Result<()> {
        for slots in [&mut self.index, &mut self.low] {
            slots.clear();
            slots.try_reserve_exact(range.len()).map_err(io::Error::other)?;
            slots.resize(range.len(), ROOT);
        }
        self.root = range.start;
        self.region = range;
        self.counter = 0;
        Ok(())
    }

    fn visit(&mut self, id: usize) -> io::Result<()> {
        let slot = id - self.region.start;
        self.index[slot] = self.counter;
        self.low[slot] = self.counter;
        self.counter += 1;
        self.stack.try_reserve(1).map_err(io::Error::other)?;
        self.work.try_reserve(1).map_err(io::Error::other)?;
        self.stack.push(id);
        self.work.push((id, 0));
        Ok(())
    }

    pub fn next_cycle(&mut self) -> io::Result<Option<Vec<usize>>> {
        loop {
            if self.work.is_empty() {
                while self.root < self.region.end
                    && (!(self.inside)(self.root) || self.index[self.root - self.region.start] != ROOT)
                {
                    self.root += 1;
                }
                if self.root == self.region.end {
                    let Some(range) = self.regions.next() else { return Ok(None) };
                    self.start_region(range.clone())?;
                    continue;
                }
                self.visit(self.root)?;
            }
            let base = self.region.start;
            let (v, mut next) = *self.work.last().unwrap();
            let row = self.graph.row(v)?;
            let mut deeper = None;
            while let Some(edge) = row.get(next) {
                next += 1;
                let w = edge.to;
                if edge.spurious || !self.region.contains(&w) || !(self.inside)(w) {
                    continue;
                }
                if self.index[w - base] == ROOT {
                    deeper = Some(w);
                    break;
                }
                if self.low[w - base] != ROOT {
                    self.low[v - base] = self.low[v - base].min(self.index[w - base]);
                }
            }
            if let Some(w) = deeper {
                self.work.last_mut().unwrap().1 = next;
                self.visit(w)?;
                continue;
            }
            self.work.pop();
            if let Some(&(parent, _)) = self.work.last() {
                self.low[parent - base] = self.low[parent - base].min(self.low[v - base]);
            }
            if self.low[v - base] != self.index[v - base] {
                continue;
            }
            if self.stack.last() == Some(&v) && !row.iter().any(|e| e.to == v && !e.spurious) {
                self.stack.pop();
                self.low[v - base] = ROOT;
                continue;
            }
            let mut component = Vec::new();
            loop {
                let w = self.stack.pop().unwrap();
                self.low[w - base] = ROOT;
                component.try_reserve(1).map_err(io::Error::other)?;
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
        assert!(graph.regions.is_empty());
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
        assert!(!graph.regions.is_empty());
        assert_eq!(graph.index.len(), 10);
        for i in (0..n).rev() {
            assert_eq!(graph.row(i).unwrap().iter().collect::<Vec<_>>(), rows[i]);
        }
        graph.disk.as_ref().unwrap().set_len(0).unwrap();
        *graph.cache.borrow_mut() = Cache::default();
        assert!(graph.row(0).is_err());
        assert!(Components::new(&graph, &|_| true).next_cycle().is_err());
    }

    #[test]
    fn graph_spill_respects_shared_limit_and_is_mandatory() {
        let mut history = History::with_test_disk(2, 2 * 41 + 1);
        for i in 0usize..5 {
            history.push(0, 0, i.wrapping_sub(1), 0, 0).unwrap();
        }
        let mut graph = Graph::default();
        for id in 0..PAGE - 1 {
            graph.push(edge(id + 1, 0)).unwrap();
            graph.finish(id, &mut history).unwrap();
        }
        let error = graph.finish(PAGE - 1, &mut history).unwrap_err();
        assert!(error.to_string().contains("DANGER_STATE_DISK_MB"));
    }

    fn goal_cuts(rows: &[Vec<Edge>], goals: &[Flags]) -> GoalCuts {
        let mut cuts = GoalCuts::new(goals.len());
        for (from, row) in rows.iter().enumerate() {
            cuts.begin_row(from, goals);
            for &edge in row {
                cuts.observe(from, edge, goals);
            }
        }
        cuts
    }

    #[test]
    fn middle_goal_blocks_a_return_unless_a_fresh_edge_can_skip_it() {
        let mut goals = [Flags::default(), Flags::default(), Flags::default()];
        let mut rows = Vec::new();
        for i in 0..7 {
            goals[0].push(i == 3);
            goals[1].push(i == 1);
            goals[2].push(i == 0);
            rows.push(vec![edge(if i == 6 { 1 } else { i + 1 }, 0)]);
        }
        rows[1].push(Edge { spurious: true, ..edge(4, 0) });
        let cuts = goal_cuts(&rows, &goals);
        assert!(cuts.covers_returns(0));
        assert!(cuts.covers_returns(1));
        assert!(!cuts.covers_returns(2));

        rows[1][1].spurious = false;
        let cuts = goal_cuts(&rows, &goals);
        assert!(!cuts.covers_returns(0));
        assert!(cuts.covers_returns(1));
        let graph = graph_of(&rows);
        let (_, members) = graph.fair_component(1, &|id| id != 3, None).unwrap().unwrap();
        assert_eq!(members, [1, 4, 5, 6].into_iter().collect());
        let steps = super::super::fair_cycle(&graph, 1, &members, 1).unwrap();
        assert_eq!(steps, [(4, 0), (5, 0), (6, 0), (1, 0)]);
    }

    #[test]
    fn goal_cuts_and_tarjan_on_all_three_vertex_graphs_and_subsets() {
        let goals: Vec<_> = (0..8).map(|subset| {
            let mut goal = Flags::default();
            for i in 0..3 {
                goal.push(subset & (1 << i) == 0);
            }
            goal
        }).collect();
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
            let cuts = goal_cuts(&rows, &goals);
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
                let keep = |id| inside[id];
                let mut components = Components::new(&graph, &keep);
                let mut labels = [None; 3];
                while let Some(group) = components.next_cycle().unwrap() {
                    for &i in &group {
                        assert!(labels[i].replace(group[0]).is_none());
                    }
                }
                for i in 0..3 {
                    if cuts.covers_returns(subset) {
                        assert!(!reachable[i][i], "missed loop at {i} in {bits} {subset}");
                    }
                    for j in 0..3 {
                        assert_eq!(labels[i].is_some() && labels[i] == labels[j],
                                   reachable[i][j] && reachable[j][i], "{bits} {subset} {i} {j}");
                    }
                }
            }
        }
    }

    #[test]
    fn disjoint_loops_use_local_scratch_and_bridging_edges_join_regions() {
        let n = PAGE * 6 + 5;
        let first = PAGE + 42;
        let second = 3 * PAGE + 1;
        let third = 5 * PAGE + 3;
        let mut rows: Vec<_> = (0..n).map(|i| {
            if i + 1 == n { vec![] } else { vec![edge(i + 1, 0)] }
        }).collect();
        rows[first].push(edge(first, 1));
        rows[second + 2].push(edge(second, 1));
        rows[third + 4].push(edge(third, 1));
        rows[n - 1].push(Edge { spurious: true, ..edge(0, 0) });
        let graph = graph_of(&rows);
        assert_eq!(graph.regions, [first..first+1, second..second+3, third..third+5]);
        let mut goal = Flags::default();
        let mut wrong = Flags::default();
        for i in 0..n {
            let on_cycle = i == first || (second..second + 3).contains(&i)
                || (third..third + 5).contains(&i);
            goal.push(on_cycle);
            wrong.push(i != second + 1);
        }
        assert!(graph.cycle_goals_hold(&goal));
        assert!(!graph.cycle_goals_hold(&wrong));
        assert_eq!(goal.count_without(&wrong), 1);
        let mut components = Components::new(&graph, &|_| true);
        for len in [1, 3, 5] {
            assert_eq!(components.next_cycle().unwrap().unwrap().len(), len);
            assert_eq!(components.index.len(), len);
        }
        assert!(components.next_cycle().unwrap().is_none());

        rows[n - 1].push(edge(second + 1, 0));
        let joined = graph_of(&rows);
        assert_eq!(joined.regions, [first..first + 1, second..n]);
        let mut components = Components::new(&joined, &|_| true);
        assert_eq!(components.next_cycle().unwrap().unwrap(), [first]);
        assert_eq!(components.next_cycle().unwrap().unwrap().len(), n - second);
        assert!(components.next_cycle().unwrap().is_none());
    }

    #[test]
    fn spurious_offer_does_not_hide_a_fair_subcycle() {
        // The action at 0 must be taken, so 0 cannot recur without
        // reaching the goal at 3. State 1 has no such obligation.
        let offer = Edge { sender: 5, ..edge(3, 1) };
        for spurious in [true, false] {
            let graph = graph_of(&[
                vec![edge(1, 0), offer],
                vec![edge(2, 0), Edge { spurious, ..offer }],
                vec![edge(0, 0), edge(1, 0)],
                vec![],
            ]);
            let found = graph.fair_component(3, &|id| id != 3, None).unwrap();
            if spurious {
                let (_, members) = found.unwrap();
                assert_eq!(members, [1, 2].into_iter().collect());
                let steps = super::super::fair_cycle(&graph, 1, &members, 3).unwrap();
                assert_eq!(steps, [(2, 0), (1, 0)]);
            } else {
                assert!(found.is_none());
            }
            // A subcycle that never visits 0 cannot witness a
            // persistence failure confined to that state.
            assert!(graph.fair_component(3, &|id| id != 3, Some(&|id| id == 0)).unwrap().is_none());
        }
    }

    #[test]
    fn pending_matches_fixed_point_and_reconstructs_only_triggered_paths() {
        // Include every three-state graph and every choice of trigger and
        // goal. A spurious edge may occur in the finite prefix.
        for bits in 0..512 {
            let mut rows = vec![Vec::new(); 3];
            for (id, row) in rows.iter_mut().enumerate() {
                for to in 0..3 {
                    if bits & (1 << (3 * id + to)) != 0 {
                        row.push(Edge { spurious: id == 1, ..edge(to, 0) });
                    }
                }
            }
            let graph = graph_of(&rows);
            for predicates in 0..64 {
                let (mut p, mut q) = (Flags::default(), Flags::default());
                let mut reachable = [false; 3];
                for (id, seed) in reachable.iter_mut().enumerate() {
                    p.push(predicates & (1 << id) != 0);
                    q.push(predicates & (8 << id) != 0);
                    *seed = p.get(id) && !q.get(id);
                }
                for _ in 0..3 {
                    for (id, row) in rows.iter().enumerate() {
                        for edge in row {
                            reachable[edge.to] |= reachable[id] && !q.get(edge.to);
                        }
                    }
                }
                let mut parents = [ROOT; 3];
                let pending = graph.pending(&p, &q, None).unwrap();
                let recorded = graph.pending(&p, &q, Some(&mut parents)).unwrap();
                for (id, &expected) in reachable.iter().enumerate() {
                    assert_eq!(pending.get(id), expected);
                    assert_eq!(recorded.get(id), expected);
                    if expected {
                        let mut at = id;
                        for _ in 0..3 {
                            assert!(!q.get(at));
                            if p.get(at) { break; }
                            assert!(rows[parents[at]].iter().any(|e| e.to == at));
                            at = parents[at];
                        }
                        assert!(p.get(at));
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
