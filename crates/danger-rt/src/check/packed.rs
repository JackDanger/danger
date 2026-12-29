//! A second snapshot tier for frontiers too wide to keep as Rust values.
//! A row refers to immutable components shared with other rows. No ID
//! is ever reused in a dictionary. Losing this entire cache is harmless:
//! the discovery log and the oracle still suffice for exact replay.

use super::{History, StateHash, StateSize};
use std::cell::Cell;
use std::collections::HashMap;
use std::hash::{BuildHasherDefault, Hash, Hasher};
use std::mem::size_of;
use std::sync::Arc;

const NONE: u32 = u32::MAX;

/// Things numbered in order, by their hash: the last with each, and for each thing the one before it
/// with the same.
#[derive(Clone, Default)]
pub(super) struct Index {
    last: HashMap<u64, u32, BuildHasherDefault<Same>>,
    before: Vec<u32>,
}

/// The hash of what is a hash already.
#[derive(Default)]
struct Same(u64);

impl Hasher for Same {
    fn finish(&self) -> u64 {
        self.0
    }

    fn write(&mut self, bytes: &[u8]) {
        bytes.iter().for_each(|&b| self.0 = self.0.rotate_left(8) ^ u64::from(b));
    }

    fn write_u64(&mut self, hash: u64) {
        self.0 = hash;
    }
}

impl Index {
    /// Adds the next thing.
    pub fn push(&mut self, hash: u64) {
        let id = self.before.len() as u32;
        self.before.push(self.last.insert(hash, id).unwrap_or(NONE));
    }

    pub fn find(&self, hash: u64, is: impl Fn(u32) -> bool) -> Option<u32> {
        let mut at = self.last(hash);
        while at != NONE && !is(at) {
            at = self.before[at as usize];
        }
        (at != NONE).then_some(at)
    }

    /// The last thing with this hash. It is not generic, so that a checker without optimization calls
    /// the one compiled here.
    fn last(&self, hash: u64) -> u32 {
        self.last.get(&hash).copied().unwrap_or(NONE)
    }
}

/// The distinct components of one kind, numbered in the order they came.
#[derive(Clone)]
struct Level<T> {
    values: Vec<T>,
    index: Index,
}

/// Components by number: those that several dictionaries share, and then those of this one alone.
#[derive(Clone)]
pub struct Dictionary<T> {
    shared: Arc<Level<T>>,
    own: Level<T>,
}

impl<T> Default for Level<T> {
    fn default() -> Self {
        Level { values: Vec::new(), index: Index::default() }
    }
}

impl<T> Default for Dictionary<T> {
    fn default() -> Self {
        Dictionary { shared: Arc::default(), own: Level::default() }
    }
}

impl<T> Dictionary<T> {
    fn get(&self, id: u32) -> Option<&T> {
        let id = id as usize;
        self.shared.values.get(id).or_else(|| self.own.values.get(id - self.shared.values.len()))
    }

    fn len(&self) -> usize {
        self.shared.values.len() + self.own.values.len()
    }

    /// Shares its components with each clone made from now on. Done once, as it keeps two levels.
    pub fn settle(&mut self) {
        if self.shared.values.is_empty() {
            self.shared = Arc::new(std::mem::take(&mut self.own));
        }
    }
}

pub struct Writer<'a> {
    remaining: &'a mut usize,
    /// The row of a state that this one may share most components with.
    near: &'a [u32],
    words: &'a mut Vec<u32>,
}

impl<'a> Writer<'a> {
    pub(super) fn new(remaining: &'a mut usize, near: &'a [u32], words: &'a mut Vec<u32>) -> Self {
        Writer { remaining, near, words }
    }

    pub fn one<T: Clone + Eq + Hash>(&mut self, dict: &mut Dictionary<T>, item: &T) -> Option<()> {
        if let Some(&id) = self.near.get(self.words.len()) {
            if dict.get(id) == Some(item) {
                self.words.push(id);
                return Some(());
            }
        }
        let mut hasher = StateHash::default();
        item.hash(&mut hasher);
        let hash = hasher.finish();
        let shared = dict.shared.values.len() as u32;
        let had = dict.shared.index.find(hash, |k| dict.shared.values[k as usize] == *item);
        let had = had.or_else(|| Some(shared + dict.own.index.find(hash, |k| dict.own.values[k as usize] == *item)?));
        let id = match had {
            Some(id) => id,
            None => {
                let id = u32::try_from(dict.len()).ok().filter(|&id| id != NONE)?;
                let mut bytes = StateSize::default();
                item.hash(&mut bytes);
                let estimate = bytes.0.saturating_mul(2).saturating_add(size_of::<T>() + 96);
                *self.remaining = self.remaining.checked_sub(estimate)?;
                dict.own.values.try_reserve(1).ok()?;
                dict.own.values.push(item.clone());
                dict.own.index.push(hash);
                id
            }
        };
        self.words.push(id);
        Some(())
    }

    pub fn many<T: Clone + Eq + Hash>(&mut self, dict: &mut Dictionary<T>, items: &[T]) -> Option<()> {
        self.words.push(u32::try_from(items.len()).ok()?);
        for item in items {
            self.one(dict, item)?;
        }
        Some(())
    }
}

pub struct Reader<'a>(&'a [u32]);

impl<'a> Reader<'a> {
    pub(super) fn new(row: &'a [u32]) -> Self {
        Reader(row)
    }

    fn next(&mut self) -> Option<u32> {
        let (&id, rest) = self.0.split_first()?;
        self.0 = rest;
        Some(id)
    }

    pub fn one<'d, T>(&mut self, dict: &'d Dictionary<T>) -> Option<&'d T> {
        dict.get(self.next()?)
    }

    /// A component that only some models write, always last.
    pub fn last<T: Clone>(&mut self, dict: &Dictionary<T>) -> Option<Option<T>> {
        if self.0.is_empty() { Some(None) } else { self.one(dict).cloned().map(Some) }
    }

    pub fn many<T: Clone>(&mut self, dict: &Dictionary<T>) -> Option<Vec<T>> {
        let count = self.next()? as usize;
        // A plain loop, as a checker without optimization makes this for each kind of process.
        let mut all = Vec::with_capacity(count.min(self.0.len()));
        for _ in 0..count {
            all.push(self.one(dict)?.clone());
        }
        Some(all)
    }

    // A visited state is compared in place without allocating a new
    // state, process vectors, message queues or user-owned collections.
    pub fn same<T: Eq>(&mut self, dict: &Dictionary<T>, items: &[T]) -> Option<bool> {
        if self.next()? as usize != items.len() {
            return Some(false);
        }
        for item in items {
            if self.one(dict)? != item {
                return Some(false);
            }
        }
        Some(true)
    }
}

/// A codec whose rows several searches write at once, each with components of its own on top of those
/// that all share.
pub trait Parts<S>: Codec<S> + Send + Sync {
    /// One that has the shared components and none of its own, once this one has settled.
    fn over(&self) -> Box<dyn Parts<S>>;
}

impl<S, C: Codec<S> + Clone + Send + Sync + 'static> Parts<S> for C {
    fn over(&self) -> Box<dyn Parts<S>> {
        Box::new(self.clone())
    }
}

pub trait Codec<S> {
    fn pack(&mut self, state: &S, out: &mut Writer<'_>) -> Option<()>;
    fn unpack(&self, input: &mut Reader<'_>) -> Option<S>;
    fn matches(&self, input: &mut Reader<'_>, state: &S) -> Option<bool>;
    /// Lets clones share the components it has.
    fn settle(&mut self);
}

// Generate the three operations from a single list of state fields.
// Building the literal in unpack also makes a missing field a compile error.
#[macro_export]
#[doc(hidden)]
macro_rules! model_snapshots {
    ($codec:ident, $state:ident, $globals:ty, $message:ty, {$($proc:ident: $locals:ty),* $(,)?}) => {
        #[derive(Clone, Default)]
        struct $codec {
            g: $crate::check::packed::Dictionary<$globals>,
            $($proc: $crate::check::packed::Dictionary<$locals>,)*
            net: $crate::check::packed::Dictionary<Vec<(usize, $message)>>,
            history: $crate::check::packed::Dictionary<Box<$crate::History<$message>>>,
        }
        impl $crate::check::packed::Codec<$state> for $codec {
            fn pack(&mut self, s: &$state, w: &mut $crate::check::packed::Writer<'_>) -> Option<()> {
                w.one(&mut self.g, &s.g)?;
                $(w.many(&mut self.$proc, &s.$proc)?;)*
                w.many(&mut self.net, &s.net.boxes)?;
                s.net.history.as_ref().map_or(Some(()), |h| w.one(&mut self.history, h))
            }
            fn unpack(&self, r: &mut $crate::check::packed::Reader<'_>) -> Option<$state> {
                Some($state {
                    g: r.one(&self.g)?.clone(),
                    $($proc: r.many(&self.$proc)?,)*
                    net: $crate::Net { boxes: r.many(&self.net)?, history: r.last(&self.history)? },
                })
            }
            fn matches(&self, r: &mut $crate::check::packed::Reader<'_>, s: &$state) -> Option<bool> {
                Some(r.one(&self.g)? == &s.g
                    $(&& r.same(&self.$proc, &s.$proc)?)*
                    && r.same(&self.net, &s.net.boxes)?
                    && r.last(&self.history)? == s.net.history)
            }
            fn settle(&mut self) {
                self.g.settle();
                $(self.$proc.settle();)*
                self.net.settle();
                self.history.settle();
            }
        }
    };
    ($codec:ident, $state:ident, $globals:ty, {$($proc:ident: $locals:ty),* $(,)?}) => {
        #[derive(Clone, Default)]
        struct $codec {
            g: $crate::check::packed::Dictionary<$globals>,
            $($proc: $crate::check::packed::Dictionary<$locals>,)*
        }
        impl $crate::check::packed::Codec<$state> for $codec {
            fn pack(&mut self, s: &$state, w: &mut $crate::check::packed::Writer<'_>) -> Option<()> {
                w.one(&mut self.g, &s.g)?;
                $(w.many(&mut self.$proc, &s.$proc)?;)*
                Some(())
            }
            fn unpack(&self, r: &mut $crate::check::packed::Reader<'_>) -> Option<$state> {
                Some($state {
                    g: r.one(&self.g)?.clone(),
                    $($proc: r.many(&self.$proc)?,)*
                })
            }
            fn matches(&self, r: &mut $crate::check::packed::Reader<'_>, s: &$state) -> Option<bool> {
                Some(r.one(&self.g)? == &s.g
                    $(&& r.same(&self.$proc, &s.$proc)?)*)
            }
            fn settle(&mut self) {
                self.g.settle();
                $(self.$proc.settle();)*
            }
        }
    };
}

pub(super) struct Cache<S> {
    codec: Box<dyn Codec<S>>,
    remaining: usize,
    words: Vec<u16>,
    row: Vec<u32>,
    width: usize,
    capacity: usize,
    origin: usize,
    first: usize,
    end: usize,
    // A back edge can outlive its target's place in the ring, even
    // when every unexpanded state still fits. Start saving future
    // evictions after the first such miss.
    archive_requested: Cell<bool>,
}

impl<S> Cache<S> {
    pub fn new(codec: Box<dyn Codec<S>>, bytes: usize, first: usize) -> Self {
        // Reserve a quarter for distinct components. The other three
        // quarters set a hard bound on the size of the circular row log.
        let remaining = bytes / 4;
        Self {
            codec, remaining, words: Vec::new(), row: Vec::new(), width: 0,
            capacity: (bytes - remaining) / size_of::<u16>(), origin: first, first, end: first,
            archive_requested: Cell::new(false),
        }
    }

    pub fn push(&mut self, id: usize, state: &S) -> Option<()> {
        debug_assert_eq!(id, self.end);
        self.row.clear();
        self.codec.pack(state, &mut Writer::new(&mut self.remaining, &[], &mut self.row))?;
        if self.row.iter().any(|&id| id > u32::from(u16::MAX)) {
            return None;
        }
        if self.width == 0 {
            self.width = self.row.len();
            self.capacity = self.capacity.checked_div(self.width)?;
            if self.capacity == 0 {
                return None;
            }
            self.words.try_reserve_exact(self.capacity * self.width).ok()?;
        }
        if self.width != self.row.len() {
            return None;
        }
        if self.end - self.first < self.capacity {
            self.words.extend(self.row.iter().map(|&id| id as u16));
        } else {
            let offset = ((self.first - self.origin) % self.capacity) * self.width;
            self.words[offset..offset + self.width].iter_mut().zip(&self.row).for_each(|(kept, &id)| *kept = id as u16);
            self.first += 1;
        }
        self.end += 1;
        Some(())
    }

    /// Preserve unexpanded rows immediately before the oldest slots in
    /// this ring are reused. History accounts for both scratch files.
    pub fn save_pending(&self, cursor: usize, history: &mut History) {
        if self.width == 0 || self.end - self.first != self.capacity {
            return;
        }
        if self.first >= cursor {
            self.archive_requested.set(true);
        }
        if self.archive_requested.get() {
            let offset = ((self.first - self.origin) % self.capacity) * self.width;
            history.save_rows(self.first, self.width, &self.words[offset..]);
        }
    }

    fn row(&self, id: usize) -> Option<&[u16]> {
        if !(self.first..self.end).contains(&id) {
            return None;
        }
        let offset = ((id - self.origin) % self.capacity) * self.width;
        Some(&self.words[offset..offset + self.width])
    }

    fn read<T>(&self, id: usize, history: &History, run: impl FnOnce(Reader<'_>) -> Option<T>) -> Option<T> {
        let wide = |row: &[u16]| -> Vec<u32> { row.iter().map(|&id| u32::from(id)).collect() };
        if let Some(row) = self.row(id) {
            return run(Reader(&wide(row)));
        }
        if !(self.origin..self.first).contains(&id) {
            return None;
        }
        self.archive_requested.set(true);
        let archive = history.archived_row(id)?;
        run(Reader(&wide(&archive)))
    }

    pub fn get(&self, id: usize, history: &History) -> Option<S> {
        self.read(id, history, |mut row| {
            let state = self.codec.unpack(&mut row)?;
            row.0.is_empty().then_some(state)
        })
    }

    pub fn matches(&self, id: usize, s: &S, history: &History) -> Option<bool> {
        self.read(id, history, |mut row| {
            let same = self.codec.matches(&mut row, s)?;
            (!same || row.0.is_empty()).then_some(same)
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[derive(Clone, Default)]
    struct Both(Dictionary<u64>, Dictionary<Vec<u8>>);

    type State = (Vec<u64>, Vec<u8>);

    impl Codec<State> for Both {
        fn pack(&mut self, s: &State, out: &mut Writer<'_>) -> Option<()> {
            out.many(&mut self.0, &s.0)?;
            out.one(&mut self.1, &s.1)
        }

        fn unpack(&self, input: &mut Reader<'_>) -> Option<State> {
            Some((input.many(&self.0)?, input.one(&self.1)?.clone()))
        }

        fn matches(&self, input: &mut Reader<'_>, s: &State) -> Option<bool> {
            Some(input.same(&self.0, &s.0)? && input.one(&self.1)? == &s.1)
        }

        fn settle(&mut self) {
            self.0.settle();
            self.1.settle();
        }
    }

    fn row(codec: &mut dyn Parts<State>, near: &[u32], s: &State) -> Vec<u32> {
        let (mut room, mut row) = (usize::MAX, Vec::new());
        codec.pack(s, &mut Writer::new(&mut room, near, &mut row)).unwrap();
        assert_eq!(codec.unpack(&mut Reader::new(&row)).as_ref(), Some(s));
        assert_eq!(codec.matches(&mut Reader::new(&row), s), Some(true));
        row
    }

    #[test]
    fn rows_are_equal_exactly_when_states_are_whatever_they_are_near_to() {
        let states: Vec<State> = (0..60u64).map(|k| ((0..k % 4).map(|j| k / 4 * j % 5).collect(), vec![(k % 7) as u8; (k % 3) as usize])).collect();
        let mut first = Both::default();
        let old: Vec<Vec<u32>> = states[..30].iter().map(|s| row(&mut first, &[], s)).collect();
        first.settle();
        for _ in 0..2 {
            // Each has the shared components, and numbers of its own for others.
            let mut over = Parts::over(&first);
            let mut rows: Vec<Vec<u32>> = Vec::new();
            for (k, s) in states.iter().enumerate() {
                let near = rows.last().or(old.last()).cloned().unwrap_or_default();
                let one = row(&mut *over, &near, s);
                assert_eq!(one, row(&mut *over, &[], s));
                assert!(k >= old.len() || one == old[k]);
                rows.push(one);
            }
            for (a, s) in rows.iter().zip(&states) {
                rows.iter().zip(&states).for_each(|(b, t)| assert_eq!(a == b, s == t));
            }
        }
    }
}
