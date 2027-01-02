//! A row is all the transitions of one state, in exploration order.
//! State numbers are dequeued in order, so offsets never change after
//! a page is sealed. Consecutive equal rows share a representation.
//! The reserved ROOT marker denotes the next discovery number in a row.
//! This makes a long chain one run per page without constraining its length.

use super::bits::Bits;
use super::{Edge, History, NO_SENDER, ROOT, history};
use std::cell::RefCell;
use std::collections::VecDeque;
use std::fs::File;
use std::io;
use std::mem::size_of;
use std::ops::Range;
use std::sync::Arc;

const PAGE: usize = 2048;
const LABEL_BYTES: usize = 5;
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

    pub fn truncate(&mut self, len: usize) {
        if len >= self.count {
            return;
        }
        self.words.truncate(len.div_ceil(64));
        if !len.is_multiple_of(64) {
            if let Some(last) = self.words.last_mut() {
                *last &= (1u64 << (len % 64)) - 1;
            }
        }
        self.count = len;
    }

    pub fn write_checkpoint(&self, w: &mut impl io::Write) -> io::Result<()> {
        w.write_all(&(self.count as u64).to_le_bytes())?;
        w.write_all(&(self.words.len() as u64).to_le_bytes())?;
        for word in &self.words {
            w.write_all(&word.to_le_bytes())?;
        }
        Ok(())
    }

    pub fn read_checkpoint(r: &mut impl io::Read) -> io::Result<Self> {
        let count = read_u64(r)? as usize;
        let word_count = read_u64(r)? as usize;
        if word_count != count.div_ceil(64) {
            return Err(io::Error::other("invalid flags length in checkpoint"));
        }
        let mut words = Vec::new();
        words.try_reserve_exact(word_count).map_err(io::Error::other)?;
        for _ in 0..word_count {
            words.push(read_u64(r)?);
        }
        Ok(Self { words, count })
    }
}

fn read_u64(r: &mut impl io::Read) -> io::Result<u64> {
    let mut b = [0u8; 8];
    r.read_exact(&mut b)?;
    Ok(u64::from_le_bytes(b))
}

fn read_u16(r: &mut impl io::Read) -> io::Result<u16> {
    let mut b = [0u8; 2];
    r.read_exact(&mut b)?;
    Ok(u16::from_le_bytes(b))
}

fn read_u8(r: &mut impl io::Read) -> io::Result<u8> {
    let mut b = [0u8; 1];
    r.read_exact(&mut b)?;
    Ok(b[0])
}

/// Progress certificates for all leads-to goals. Rows arrive in increasing
/// state order, so the largest target of earlier non-spurious steps tells
/// us whether any step can cross a state without visiting it.
#[derive(Clone)]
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

    pub fn write_checkpoint(&self, w: &mut impl io::Write) -> io::Result<()> {
        w.write_all(&(self.furthest as u64).to_le_bytes())?;
        w.write_all(&(self.goals.len() as u64).to_le_bytes())?;
        for cut in &self.goals {
            w.write_all(&(cut.latest as u64).to_le_bytes())?;
            w.write_all(&[u8::from(cut.missed)])?;
        }
        Ok(())
    }

    pub fn read_checkpoint(r: &mut impl io::Read, expected_goals: usize) -> io::Result<Self> {
        let furthest = read_u64(r)? as usize;
        let len = read_u64(r)? as usize;
        if len != expected_goals {
            return Err(io::Error::other("invalid goal cut count in checkpoint"));
        }
        let mut goals = Vec::with_capacity(len);
        for _ in 0..len {
            let latest = read_u64(r)? as usize;
            let missed = read_u8(r)?;
            if missed > 1 {
                return Err(io::Error::other("invalid goal cut flag in checkpoint"));
            }
            goals.push(Cut { latest, missed: missed != 0 });
        }
        Ok(Self { furthest, goals })
    }
}

/// The page that is being written.
#[derive(Default)]
struct Open {
    // First state (relative to page start), first edge.
    runs: Vec<(usize, usize)>,
    edges: Vec<Edge>,
}

fn invalid() -> io::Error {
    io::Error::other("invalid page in the liveness graph")
}

impl Open {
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
}

/// What an edge says besides where it leads.
type Label = (u16, u16, bool);

/// A finished page. An edge is where it leads, counted from the lowest that one of the page leads to, and
/// the number of its label among the page's few. So it takes the bits that its page needs, and still has
/// a place of its own.
#[derive(Default)]
struct Page {
    /// One bit for each state, set if its edges are not those of the state before it, and how many
    /// are set before each word.
    runs: [u64; PAGE / 64],
    before: [u16; PAGE / 64],
    /// The first edge of each run, and then how many edges there are.
    starts: Bits,
    lowest: usize,
    labels: Vec<Label>,
    /// The bits of an edge that are its label.
    label: u32,
    edges: Bits,
}

impl Page {
    fn of(open: &Open) -> io::Result<Self> {
        let mut page = Page::default();
        for &(row, _) in &open.runs {
            page.runs[row / 64] |= 1 << (row % 64);
        }
        page.count();
        page.starts = Bits::new(Bits::width(open.edges.len() as u64), open.runs.len() + 1)?;
        open.runs.iter().enumerate().for_each(|(k, &(_, first))| page.starts.set(k, first as u64));
        page.starts.set(open.runs.len(), open.edges.len() as u64);
        let label = |e: &Edge| (e.pid, e.sender, e.spurious);
        for edge in &open.edges {
            if page.labels.last() != Some(&label(edge)) {
                page.labels.try_reserve(1).map_err(io::Error::other)?;
                page.labels.push(label(edge));
            }
        }
        page.labels.sort_unstable();
        page.labels.dedup();
        page.labels.shrink_to_fit();
        let targets = || open.edges.iter().map(|e| e.to).filter(|&to| to != ROOT);
        page.lowest = targets().min().unwrap_or(0);
        // Zero stands for `ROOT`.
        let most = targets().max().map_or(0, |to| (to - page.lowest) as u64 + 1);
        page.label = Bits::width((page.labels.len() as u64).saturating_sub(1));
        let width = Bits::width(most) + page.label;
        if width > 64 {
            return Err(io::Error::other("state IDs no longer fit an edge"));
        }
        page.edges = Bits::new(width, open.edges.len())?;
        for (k, edge) in open.edges.iter().enumerate() {
            let to = if edge.to == ROOT { 0 } else { (edge.to - page.lowest) as u64 + 1 };
            let label = page.labels.binary_search(&label(edge)).expect("each label is listed") as u64;
            page.edges.set(k, to << page.label | label);
        }
        Ok(page)
    }

    /// Counts the runs before each word.
    fn count(&mut self) {
        let mut before = 0;
        for (runs, kept) in self.runs.iter().zip(&mut self.before) {
            *kept = before;
            before += runs.count_ones() as u16;
        }
    }

    /// The edges of the state at `row`, by their place.
    #[inline]
    fn row(&self, row: usize) -> Range<usize> {
        let up_to = self.runs[row / 64] & (u64::MAX >> (63 - row % 64));
        let run = self.before[row / 64] as usize + up_to.count_ones() as usize;
        self.starts.get(run - 1) as usize..self.starts.get(run) as usize
    }

    #[inline]
    fn edge(&self, i: usize) -> Edge {
        let word = self.edges.get(i);
        let (pid, sender, spurious) = self.labels[(word & ((1 << self.label) - 1)) as usize];
        let to = word >> self.label;
        Edge { to: if to == 0 { ROOT } else { self.lowest + to as usize - 1 }, pid, sender, spurious }
    }

    fn bytes(&self) -> usize {
        size_of::<Self>() + (self.starts.words.capacity() + self.edges.words.capacity()) * 8 + self.labels.capacity() * size_of::<Label>()
    }

    fn encode(&self, out: &mut Vec<u8>) -> io::Result<()> {
        let words = [self.lowest as u64, self.labels.len() as u64, u64::from(self.starts.width), u64::from(self.edges.width)];
        out.try_reserve(8 * (words.len() + self.runs.len() + self.starts.words.len() + self.edges.words.len()) + LABEL_BYTES * self.labels.len()).map_err(io::Error::other)?;
        for word in words.iter().chain(&self.runs).chain(&self.starts.words).chain(&self.edges.words) {
            out.extend_from_slice(&word.to_le_bytes());
        }
        for (pid, sender, spurious) in &self.labels {
            out.extend_from_slice(&pid.to_le_bytes());
            out.extend_from_slice(&sender.to_le_bytes());
            out.push(u8::from(*spurious));
        }
        Ok(())
    }

    fn decode(bytes: &[u8], count: usize) -> io::Result<Self> {
        let mut rest = bytes;
        let mut words = |n: usize| -> io::Result<Vec<u64>> {
            let (these, others) = rest.split_at_checked(n.checked_mul(8).ok_or_else(invalid)?).ok_or_else(invalid)?;
            rest = others;
            Ok(these.as_chunks::<8>().0.iter().map(|word| u64::from_le_bytes(*word)).collect())
        };
        let head = words(4)?;
        let small = |word: u64| usize::try_from(word).map_err(|_| invalid());
        let width = |word: u64| u32::try_from(word).ok().filter(|&width| width <= 64).ok_or_else(invalid);
        let mut page = Page { lowest: small(head[0])?, runs: words(PAGE / 64)?.try_into().map_err(|_| invalid())?, ..Page::default() };
        page.count();
        let (labels, runs) = (small(head[1])?, page.runs.iter().map(|word| word.count_ones() as usize).sum::<usize>());
        if page.runs[0] & 1 == 0 {
            return Err(invalid());
        }
        page.starts.width = width(head[2])?;
        page.starts.words = words(Bits::size(page.starts.width, runs + 1).ok_or_else(invalid)?)?;
        let edges = small(page.starts.get(runs))?;
        if page.starts.get(0) != 0 || (0..runs).any(|k| page.starts.get(k) > page.starts.get(k + 1)) {
            return Err(invalid());
        }
        page.edges.width = width(head[3])?;
        page.edges.words = words(Bits::size(page.edges.width, edges).ok_or_else(invalid)?)?;
        page.label = Bits::width((labels as u64).saturating_sub(1));
        let (all, trailing) = rest.as_chunks::<LABEL_BYTES>();
        if !trailing.is_empty() || all.len() != labels || page.label > page.edges.width || edges > 0 && labels == 0 {
            return Err(invalid());
        }
        for label in all {
            let (pid, sender) = (u16::from_le_bytes([label[0], label[1]]), u16::from_le_bytes([label[2], label[3]]));
            if pid >= 64 || label[4] > 1 {
                return Err(invalid());
            }
            page.labels.push((pid, sender, label[4] != 0));
        }
        let listed = |word: u64| word & ((1 << page.label) - 1) < labels as u64;
        let known = |word: u64| word >> page.label == 0 || small(word >> page.label).is_ok_and(|to| page.lowest.checked_add(to - 1).is_some_and(|to| to < count));
        if (0..edges).map(|k| page.edges.get(k)).any(|word| !listed(word) || !known(word)) {
            return Err(invalid());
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
        (i < self.end - self.first).then(|| self.resolve(self.page.edge(self.first + i)))
    }

    pub fn iter(&self) -> impl Iterator<Item = Edge> + '_ {
        (self.first..self.end).map(|k| self.resolve(self.page.edge(k)))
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
    current: Open,
    pending: Vec<Edge>,
    hot: Vec<Arc<Page>>,
    resident: usize,
    disk: Option<File>,
    index: Vec<(u64, usize)>,
    cache: RefCell<Cache>,
    // What a used component promises of every real run: each `p` state is followed by a `q` state.
    // A run that breaks one is no run of the real system, so no claim is judged on it.
    assumed: RefCell<Vec<(Flags, Flags)>>,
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
            assumed: self.assumed.clone(),
            ..Self::default()
        })
    }

    pub fn len(&self) -> usize {
        self.count
    }

    /// Takes every run to reach a `q` state after each `p` state: a component's `leads_to`
    /// guarantee, proved in its own file (docs/formal-induction.md#liveness-through-a-component).
    pub fn assume(&self, p: Flags, q: Flags) {
        self.assumed.borrow_mut().push((p, q));
    }

    /// The `leads_to` guarantees taken of every run, as `(p, q)`.
    pub fn assumed(&self) -> std::cell::Ref<'_, Vec<(Flags, Flags)>> {
        self.assumed.borrow()
    }

    /// No run of the real system stops in this state: a component has promised to move on from it.
    pub fn excused(&self, id: usize) -> bool {
        self.assumed.borrow().iter().any(|(p, q)| p.get(id) && !q.get(id))
    }

    /// A fair run may stop in this state: no fair process is enabled, and no component has promised
    /// to move on from it.
    pub fn stops(&self, id: usize, fair: u64) -> io::Result<bool> {
        Ok(!self.excused(id) && self.row(id)?.permits_stutter(fair))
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
        if edge.to == self.count + 1 {
            edge.to = ROOT;
        }
        self.pending.try_reserve(1).map_err(io::Error::other)?;
        self.pending.push(edge);
        Ok(())
    }

    pub fn abort_row(&mut self) {
        self.pending.clear();
    }

    fn record_regions(&mut self) -> io::Result<()> {
        for edge in &self.pending {
            if !edge.spurious && edge.to != ROOT && edge.to <= self.count {
                let mut start = edge.to;
                while self.regions.last().is_some_and(|r| (r.end - 1) / PAGE >= start / PAGE) {
                    start = start.min(self.regions.pop().unwrap().start);
                }
                self.regions.try_reserve(1).map_err(io::Error::other)?;
                self.regions.push(start..self.count + 1);
            }
        }
        Ok(())
    }

    pub fn write_checkpoint(&self, w: &mut impl io::Write) -> io::Result<()> {
        w.write_all(&(self.count as u64).to_le_bytes())?;
        w.write_all(&(self.regions.len() as u64).to_le_bytes())?;
        for r in &self.regions {
            w.write_all(&(r.start as u64).to_le_bytes())?;
            w.write_all(&(r.end as u64).to_le_bytes())?;
        }
        let sealed_pages = self.index.len() + self.hot.len();
        w.write_all(&(sealed_pages as u64).to_le_bytes())?;
        let mut buf = Vec::new();
        for &(off, size) in &self.index {
            buf.clear();
            buf.try_reserve_exact(size).map_err(io::Error::other)?;
            buf.resize(size, 0);
            history::read_at(self.disk.as_ref().ok_or_else(invalid)?, &mut buf, off)?;
            w.write_all(&(buf.len() as u64).to_le_bytes())?;
            w.write_all(&buf)?;
        }
        for page in &self.hot {
            buf.clear();
            page.encode(&mut buf)?;
            w.write_all(&(buf.len() as u64).to_le_bytes())?;
            w.write_all(&buf)?;
        }
        w.write_all(&(self.current.runs.len() as u64).to_le_bytes())?;
        for &(row, first) in &self.current.runs {
            w.write_all(&(row as u64).to_le_bytes())?;
            w.write_all(&(first as u64).to_le_bytes())?;
        }
        w.write_all(&(self.current.edges.len() as u64).to_le_bytes())?;
        for edge in &self.current.edges {
            let to = if edge.to == ROOT { u64::MAX } else { edge.to as u64 };
            w.write_all(&to.to_le_bytes())?;
            w.write_all(&edge.pid.to_le_bytes())?;
            w.write_all(&edge.sender.to_le_bytes())?;
            w.write_all(&[u8::from(edge.spurious)])?;
        }
        Ok(())
    }

    pub fn read_checkpoint(r: &mut impl io::Read, state_count: usize, history: &mut History) -> io::Result<Self> {
        let count = read_u64(r)? as usize;
        if count > state_count {
            return Err(invalid());
        }
        let region_count = read_u64(r)? as usize;
        let mut regions = Vec::new();
        regions.try_reserve_exact(region_count).map_err(io::Error::other)?;
        for _ in 0..region_count {
            let start = read_u64(r)? as usize;
            let end = read_u64(r)? as usize;
            if start >= end || end > count {
                return Err(invalid());
            }
            regions.push(start..end);
        }
        let sealed_pages = read_u64(r)? as usize;
        if sealed_pages != count / PAGE {
            return Err(invalid());
        }
        let mut graph = Self { count, regions, ..Self::default() };
        let mut buf = Vec::new();
        for page_idx in 0..sealed_pages {
            let size = read_u64(r)? as usize;
            buf.clear();
            buf.try_reserve_exact(size).map_err(io::Error::other)?;
            buf.resize(size, 0);
            r.read_exact(&mut buf)?;
            let page = Arc::new(Page::decode(&buf, state_count)?);
            if (page_idx + 1) * PAGE == state_count && page.row(PAGE - 1).any(|k| page.edge(k).to == ROOT) {
                return Err(invalid());
            }
            graph.resident += page.bytes();
            graph.hot.push(page);
            if graph.resident >= history.snapshot_bytes() / 2 {
                graph.spill(history)?;
            }
        }
        let run_count = read_u64(r)? as usize;
        graph.current.runs.try_reserve_exact(run_count).map_err(io::Error::other)?;
        for _ in 0..run_count {
            let row = read_u64(r)? as usize;
            let first = read_u64(r)? as usize;
            if row >= PAGE {
                return Err(invalid());
            }
            graph.current.runs.push((row, first));
        }
        let edge_count = read_u64(r)? as usize;
        graph.current.edges.try_reserve_exact(edge_count).map_err(io::Error::other)?;
        for _ in 0..edge_count {
            let raw_to = read_u64(r)?;
            let to = if raw_to == u64::MAX {
                ROOT
            } else {
                let to = usize::try_from(raw_to).map_err(|_| invalid())?;
                if to >= state_count {
                    return Err(invalid());
                }
                to
            };
            let pid = read_u16(r)?;
            let sender = read_u16(r)?;
            let spurious = read_u8(r)?;
            if pid >= 64 || spurious > 1 {
                return Err(invalid());
            }
            graph.current.edges.push(Edge { to, pid, sender, spurious: spurious != 0 });
        }
        if graph.current.runs.iter().any(|&(_, first)| first > edge_count) {
            return Err(invalid());
        }
        Ok(graph)
    }

    pub fn no_strong_action(&self) -> bool {
        self.pending.iter().all(|e| e.sender == NO_SENDER)
    }

    /// `finish` for a graph small enough to keep in memory.
    pub fn finish_in_memory(&mut self, state: usize) -> io::Result<()> {
        debug_assert_eq!(self.count, state);
        self.record_regions()?;
        self.current.push(state, &self.pending)?;
        self.pending.clear();
        self.count += 1;
        if self.count.is_multiple_of(PAGE) {
            self.seal()?;
        }
        Ok(())
    }

    pub fn finish(&mut self, state: usize, history: &mut History) -> io::Result<()> {
        debug_assert_eq!(self.count, state);
        self.record_regions()?;
        self.current.push(state, &self.pending)?;
        self.pending.clear();
        self.count += 1;
        if self.count.is_multiple_of(PAGE) {
            self.seal()?;
            if self.resident >= history.snapshot_bytes() / 2 {
                self.spill(history)?;
            }
        }
        Ok(())
    }

    pub fn seal(&mut self) -> io::Result<()> {
        if !self.current.runs.is_empty() {
            let page = Page::of(&self.current)?;
            self.resident += page.bytes();
            self.hot.push(Arc::new(page));
            self.current.runs.clear();
            self.current.edges.clear();
        }
        Ok(())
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
        if (index + 1) * PAGE == self.count && page.row(PAGE - 1).any(|k| page.edge(k).to == ROOT) {
            return Err(invalid());
        }
        self.cache.borrow_mut().keep(index, &page);
        Ok(page)
    }

    pub fn row(&self, id: usize) -> io::Result<Row> {
        if id >= self.count {
            return Err(invalid());
        }
        let page = self.page(id / PAGE)?;
        let Range { start: first, end } = page.row(id % PAGE);
        Ok(Row { page, id, first, end })
    }
}

/// Iterative Tarjan traversal. Emit one cyclic component at a time.
/// A state's number and the lowest that it reaches are one: the state begins its component exactly
/// if no edge made its number less. States are counted from the start of their region.
/// Skip acyclic singletons without allocating a vector for each.
pub(super) struct Components<'a> {
    graph: &'a Graph,
    inside: &'a dyn Fn(usize) -> bool,
    regions: std::slice::Iter<'a, Range<usize>>,
    region: Range<usize>,
    root: usize,
    counter: u32,
    lowest: Vec<u32>,
    stack: Vec<u32>,
    work: Vec<Frame>,
}

/// The number of a state not visited yet, and of one whose component is complete, which is above that
/// of any other.
const UNSEEN: u32 = 0;
const DONE: u32 = u32::MAX;

/// A state whose edges are followed: the next one, and whether an edge has led to a lower number.
#[derive(Clone, Copy)]
struct Frame {
    state: u32,
    next: u32,
}

const LOWERED: u32 = 1 << 31;

impl<'a> Components<'a> {
    pub fn new(graph: &'a Graph, inside: &'a dyn Fn(usize) -> bool) -> Self {
        Self {
            graph, inside, regions: graph.regions.iter(), region: 0..0,
            root: 0, counter: UNSEEN, lowest: Vec::new(), stack: Vec::new(), work: Vec::new(),
        }
    }

    // A cut between regions cannot be crossed from right to left.
    // Thus no cycle can use two regions. Reuse just the largest
    // region's scratch space and skip any acyclic prefix or suffix.
    fn start_region(&mut self, range: Range<usize>) -> io::Result<()> {
        if range.len() >= DONE as usize {
            return Err(io::Error::other("the liveness graph has too many states"));
        }
        self.lowest.clear();
        self.lowest.try_reserve_exact(range.len()).map_err(io::Error::other)?;
        self.lowest.resize(range.len(), UNSEEN);
        self.root = range.start;
        self.region = range;
        self.counter = UNSEEN;
        Ok(())
    }

    fn visit(&mut self, state: u32) -> io::Result<()> {
        self.counter += 1;
        self.lowest[state as usize] = self.counter;
        self.stack.try_reserve(1).map_err(io::Error::other)?;
        self.work.try_reserve(1).map_err(io::Error::other)?;
        self.stack.push(state);
        self.work.push(Frame { state, next: 0 });
        Ok(())
    }

    /// Says that the state followed last reaches one with this number.
    fn lower(&mut self, number: u32) {
        if let Some(frame) = self.work.last_mut() {
            let lowest = &mut self.lowest[frame.state as usize];
            if number < *lowest {
                *lowest = number;
                frame.next |= LOWERED;
            }
        }
    }

    pub fn next_cycle(&mut self) -> io::Result<Option<Vec<usize>>> {
        loop {
            if self.work.is_empty() {
                while self.root < self.region.end
                    && (!(self.inside)(self.root) || self.lowest[self.root - self.region.start] != UNSEEN)
                {
                    self.root += 1;
                }
                if self.root == self.region.end {
                    let Some(range) = self.regions.next() else { return Ok(None) };
                    self.start_region(range.clone())?;
                    continue;
                }
                self.visit((self.root - self.region.start) as u32)?;
            }
            let base = self.region.start;
            let Frame { state: v, next } = *self.work.last().unwrap();
            let row = self.graph.row(base + v as usize)?;
            let mut next = next & !LOWERED;
            let mut deeper = None;
            while let Some(edge) = row.get(next as usize) {
                next += 1;
                let w = edge.to;
                if edge.spurious || !self.region.contains(&w) || !(self.inside)(w) {
                    continue;
                }
                match self.lowest[w - base] {
                    UNSEEN => {
                        deeper = Some((w - base) as u32);
                        break;
                    }
                    number => self.lower(number),
                }
            }
            if let Some(w) = deeper {
                let frame = self.work.last_mut().unwrap();
                frame.next = frame.next & LOWERED | next;
                self.visit(w)?;
                continue;
            }
            let lowered = self.work.pop().unwrap().next & LOWERED != 0;
            if lowered {
                self.lower(self.lowest[v as usize]);
                continue;
            }
            if self.stack.last() == Some(&v) && !row.iter().any(|e| e.to == base + v as usize && !e.spurious) {
                self.stack.pop();
                self.lowest[v as usize] = DONE;
                continue;
            }
            let mut component = Vec::new();
            loop {
                let w = self.stack.pop().unwrap();
                self.lowest[w as usize] = DONE;
                component.try_reserve(1).map_err(io::Error::other)?;
                component.push(base + w as usize);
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
        graph.seal().unwrap();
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
        graph.seal().unwrap();
        assert!(graph.regions.is_empty());
        assert_eq!(graph.hot.iter().map(|p| p.starts.get(p.runs.iter().map(|word| word.count_ones() as usize).sum()) as usize).sum::<usize>(), 4);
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
    fn pages_with_far_targets_and_many_labels_are_read_back() {
        let far = (1 << 50) + 12_345;
        for (step, labels) in [(1usize, 1usize), (far / PAGE, 1), (977, 700), (0, 64), (far / PAGE, 5000)] {
            let mut open = Open::default();
            let mut rows = Vec::new();
            for row in 0..PAGE {
                let edges: Vec<Edge> = (0..row % 5).map(|k| {
                    let label = (row * 5 + k) % labels;
                    let to = if (row + k).is_multiple_of(9) { ROOT } else { 77 + step * row };
                    Edge { to, pid: (label % 64) as u16, sender: (label / 64) as u16, spurious: label.is_multiple_of(3) }
                }).collect();
                open.push(row, &edges).unwrap();
                rows.push(edges);
            }
            let page = Page::of(&open).unwrap();
            let mut data = Vec::new();
            page.encode(&mut data).unwrap();
            let read = Page::decode(&data, usize::MAX).unwrap();
            for (row, edges) in rows.iter().enumerate() {
                for page in [&page, &read] {
                    assert_eq!(page.row(row).map(|k| page.edge(k)).collect::<Vec<_>>(), *edges, "{step} {labels} {row}");
                }
            }
            assert!(Page::decode(&data, 77).is_err(), "a target past the last state");
            for cut in [0, 1, data.len() / 2, data.len() - 1] {
                assert!(Page::decode(&data[..cut], usize::MAX).is_err());
            }
        }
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
    fn a_loop_that_breaks_a_promise_is_no_fair_run_and_a_state_promised_to_move_is_no_stop() {
        let flags = |on: &[usize]| {
            let mut f = Flags::default();
            (0..4).for_each(|id| f.push(on.contains(&id)));
            f
        };
        let rows = vec![vec![edge(1, 0)], vec![edge(2, 0)], vec![edge(1, 0), edge(3, 0)], vec![]];
        let graph = graph_of(&rows);
        assert!(graph.fair_component(1, &|_| true, None).unwrap().is_some());
        assert!(graph.stops(3, 1).unwrap());
        // 1 is promised to be followed by 0 or 3: the loop 1, 2 never comes to either.
        graph.assume(flags(&[1]), flags(&[0, 3]));
        assert!(graph.fair_component(1, &|_| true, None).unwrap().is_none());
        assert!(graph.stops(3, 1).unwrap());
        // Promised to be followed by 2, which the loop passes: it stays, and the loop shown passes 2.
        let graph = graph_of(&rows);
        graph.assume(flags(&[1, 3]), flags(&[2]));
        let (_, members) = graph.fair_component(1, &|_| true, None).unwrap().unwrap();
        assert_eq!(members, [1, 2].into_iter().collect());
        assert!(super::super::fair_cycle(&graph, 1, &members, 1).unwrap().iter().any(|&(s, _)| s == 2));
        assert!(!graph.stops(3, 1).unwrap());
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
            assert_eq!(components.lowest.len(), len);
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
