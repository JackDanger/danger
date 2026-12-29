//! A second snapshot tier for frontiers too wide to keep as Rust values.
//! A row refers to immutable components shared with other rows. No ID
//! is ever reused in a dictionary. Losing this entire cache is harmless:
//! the discovery log and the oracle still suffice for exact replay.

use super::{History, StateHash, StateSize};
use std::cell::Cell;
use std::collections::HashMap;
use std::hash::{BuildHasherDefault, Hash};
use std::mem::size_of;
use std::rc::Rc;

pub struct Dictionary<T> {
    ids: HashMap<Rc<T>, u16, BuildHasherDefault<StateHash>>,
    values: Vec<Rc<T>>,
}

impl<T> Default for Dictionary<T> {
    fn default() -> Self {
        Self { ids: HashMap::default(), values: Vec::new() }
    }
}

pub struct Writer<'a> {
    remaining: &'a mut usize,
    words: &'a mut Vec<u16>,
}

impl Writer<'_> {
    pub fn one<T: Clone + Eq + Hash>(&mut self, dict: &mut Dictionary<T>, item: &T) -> Option<()> {
        let id = if let Some(&id) = dict.ids.get(item) {
            id
        } else {
            let id = u16::try_from(dict.values.len()).ok()?;
            let mut bytes = StateSize::default();
            item.hash(&mut bytes);
            let estimate = bytes.0.saturating_mul(2).saturating_add(size_of::<T>() + 96);
            *self.remaining = self.remaining.checked_sub(estimate)?;
            dict.ids.try_reserve(1).ok()?;
            dict.values.try_reserve(1).ok()?;
            let value = Rc::new(item.clone());
            dict.ids.insert(Rc::clone(&value), id);
            dict.values.push(value);
            id
        };
        self.words.push(id);
        Some(())
    }

    pub fn many<T: Clone + Eq + Hash>(&mut self, dict: &mut Dictionary<T>, items: &[T]) -> Option<()> {
        self.words.push(u16::try_from(items.len()).ok()?);
        for item in items {
            self.one(dict, item)?;
        }
        Some(())
    }
}

pub struct Reader<'a>(&'a [u16]);

impl Reader<'_> {
    fn next(&mut self) -> Option<usize> {
        let (&id, rest) = self.0.split_first()?;
        self.0 = rest;
        Some(id as usize)
    }

    pub fn one<'d, T>(&mut self, dict: &'d Dictionary<T>) -> Option<&'d T> {
        Some(dict.values.get(self.next()?)?.as_ref())
    }

    /// A component that only some models write, always last.
    pub fn last<T: Clone>(&mut self, dict: &Dictionary<T>) -> Option<Option<T>> {
        if self.0.is_empty() { Some(None) } else { self.one(dict).cloned().map(Some) }
    }

    pub fn many<T: Clone>(&mut self, dict: &Dictionary<T>) -> Option<Vec<T>> {
        (0..self.next()?).map(|_| self.one(dict).cloned()).collect()
    }

    // A visited state is compared in place without allocating a new
    // state, process vectors, message queues or user-owned collections.
    pub fn same<T: Eq>(&mut self, dict: &Dictionary<T>, items: &[T]) -> Option<bool> {
        if self.next()? != items.len() {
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

pub trait Codec<S> {
    fn pack(&mut self, state: &S, out: &mut Writer<'_>) -> Option<()>;
    fn unpack(&self, input: &mut Reader<'_>) -> Option<S>;
    fn matches(&self, input: &mut Reader<'_>, state: &S) -> Option<bool>;
}

// Generate the three operations from a single list of state fields.
// Building the literal in unpack also makes a missing field a compile error.
#[macro_export]
#[doc(hidden)]
macro_rules! model_snapshots {
    ($codec:ident, $state:ident, $globals:ty, $message:ty, {$($proc:ident: $locals:ty),* $(,)?}) => {
        #[derive(Default)]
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
        }
    };
    ($codec:ident, $state:ident, $globals:ty, {$($proc:ident: $locals:ty),* $(,)?}) => {
        #[derive(Default)]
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
        }
    };
}

pub(super) struct Cache<S> {
    codec: Box<dyn Codec<S>>,
    remaining: usize,
    words: Vec<u16>,
    row: Vec<u16>,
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
        self.codec.pack(state, &mut Writer { remaining: &mut self.remaining, words: &mut self.row })?;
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
            self.words.extend_from_slice(&self.row);
        } else {
            let offset = ((self.first - self.origin) % self.capacity) * self.width;
            self.words[offset..offset + self.width].copy_from_slice(&self.row);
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

    fn reader(&self, id: usize) -> Option<Reader<'_>> {
        if !(self.first..self.end).contains(&id) {
            return None;
        }
        let offset = ((id - self.origin) % self.capacity) * self.width;
        Some(Reader(&self.words[offset..offset + self.width]))
    }

    fn read<T>(&self, id: usize, history: &History, run: impl FnOnce(Reader<'_>) -> Option<T>) -> Option<T> {
        if let Some(row) = self.reader(id) {
            return run(row);
        }
        if !(self.origin..self.first).contains(&id) {
            return None;
        }
        self.archive_requested.set(true);
        let archive = history.archived_row(id)?;
        run(Reader(&archive))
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
