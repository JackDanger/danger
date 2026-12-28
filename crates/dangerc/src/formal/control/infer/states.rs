//! The states of real runs. All have the same terms, so only their values are kept, end to end.

use std::hash::BuildHasher as _;
use std::sync::Arc;

use super::super::term::{Env, Known as _, Memo, Numbered, Value, T};

/// How many states one allocation has. A reader takes them one part at a time, and frees each part then.
const PART: usize = 4096;
const NONE: u32 = u32::MAX;

#[derive(Clone, Default)]
pub(super) struct States {
    /// Each term once, in order.
    terms: Arc<[T]>,
    /// Where each value that [`States::insert`] is given goes.
    order: Vec<usize>,
    parts: Vec<Vec<Option<Value>>>,
    count: usize,
    /// Numbers of states since the last [`States::forget`], each at the first free place from the
    /// one that its hash names.
    places: Vec<u32>,
    first: usize,
}

/// One of the states.
#[derive(Clone, Copy)]
pub(super) struct State<'s> {
    terms: &'s [T],
    values: &'s [Option<Value>],
}

impl State<'_> {
    pub fn get(&self, t: T) -> Option<&Value> {
        self.values[self.terms.binary_search(&t).ok()?].as_ref()
    }

    fn known(&self) -> impl Iterator<Item = (T, Value)> + '_ {
        self.terms.iter().zip(self.values).filter_map(|(t, v)| Some((*t, v.clone()?)))
    }

    pub fn env(&self) -> Env {
        self.known().collect()
    }

    /// Makes this state all that `memo` knows.
    pub fn show(&self, memo: &mut Memo) {
        memo.clear();
        self.known().for_each(|(t, v)| memo.put(t, v));
    }
}

impl States {
    /// None yet, of these terms. If one is there twice, the last value given for it counts.
    pub fn of(order: &[T]) -> Self {
        let mut terms = order.to_vec();
        terms.sort_unstable();
        terms.dedup();
        let order = order.iter().filter_map(|t| terms.binary_search(t).ok()).collect();
        States { terms: terms.into(), order, ..States::default() }
    }

    fn values(&self, k: usize) -> &[Option<Value>] {
        &self.parts[k / PART][k % PART * self.terms.len()..][..self.terms.len()]
    }

    pub fn get(&self, k: usize) -> State<'_> {
        State { terms: &self.terms, values: self.values(k) }
    }

    pub fn iter(&self) -> impl Iterator<Item = State<'_>> {
        (0..self.count).map(|k| self.get(k))
    }

    /// Where the number of a state with these values is, or where it would go.
    fn place(&self, values: &[Option<Value>]) -> usize {
        let last = self.places.len() - 1;
        let mut at = (Numbered::default().hash_one(values).wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 32) as usize & last;
        while self.places[at] != NONE && self.values(self.places[at] as usize) != values {
            at = (at + 1) & last;
        }
        at
    }

    /// The number of the state with these values, and whether it is new.
    pub fn insert(&mut self, given: impl Iterator<Item = Option<Value>>) -> (usize, bool) {
        let mut values = vec![None; self.terms.len()];
        for (at, v) in self.order.iter().zip(given) {
            if v.is_some() {
                values[*at] = v;
            }
        }
        if 4 * (self.count - self.first + 1) > 3 * self.places.len() {
            let places = (2 * self.places.len()).max(64);
            self.places.clear();
            self.places.resize(places, NONE);
            for k in self.first..self.count {
                let at = self.place(self.values(k));
                self.places[at] = k as u32;
            }
        }
        let at = self.place(&values);
        if self.places[at] != NONE {
            return (self.places[at] as usize, false);
        }
        self.places[at] = u32::try_from(self.count).expect("fewer states than numbers for them");
        if self.count.is_multiple_of(PART) {
            self.parts.push(Vec::new());
        }
        self.parts[self.count / PART].append(&mut values);
        self.count += 1;
        (self.count - 1, true)
    }

    /// Takes every state from here on for new, whatever was there before.
    pub fn forget(&mut self) {
        self.places = Vec::new();
        self.first = self.count;
    }

    /// The same states, some at a time.
    pub fn split(self) -> impl Iterator<Item = States> {
        let (terms, count) = (self.terms, self.count);
        self.parts.into_iter().enumerate().map(move |(n, part)| {
            States { terms: terms.clone(), parts: vec![part], count: (count - n * PART).min(PART), ..States::default() }
        })
    }
}

#[cfg(test)]
mod tests {
    use super::{States, Value, PART};

    #[test]
    fn keeps_each_state_once_until_told_to_forget() {
        let mut all = States::of(&[7, 3, 5, 3]);
        let word = |n: usize| Some(Value::Word(n as u64));
        let mut add = |n: usize| all.insert([word(n), word(1), None, word(n / 2)].into_iter());
        for n in 0..2 * PART + 10 {
            assert_eq!(add(n), (n, true));
        }
        assert_eq!(add(5), (5, false));
        assert_eq!((all.get(5).get(7), all.get(5).get(3), all.get(5).get(5)), (word(5).as_ref(), word(2).as_ref(), None));
        assert_eq!(all.get(5).env().len(), 2);
        all.forget();
        let again = [word(5), None, None, word(2)];
        assert_eq!(all.insert(again.clone().into_iter()), (2 * PART + 10, true));
        assert_eq!(all.insert(again.into_iter()), (2 * PART + 10, false));
        let first: Vec<Option<Value>> = all.iter().map(|s| s.get(7).cloned()).collect();
        let parts: Vec<Vec<Option<Value>>> = all.split().map(|p| p.iter().map(|s| s.get(7).cloned()).collect()).collect();
        assert_eq!(parts.iter().map(Vec::len).collect::<Vec<_>>(), [PART, PART, 11]);
        assert_eq!(parts.concat(), first);
    }
}
