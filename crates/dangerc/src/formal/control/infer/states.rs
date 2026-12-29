//! The states of real runs. All have the same terms, so a state is a row of their values.

use std::collections::HashMap;

use super::super::term::{Env, Known as _, Memo, Numbered, Value, T};
use super::rows::Rows;

#[derive(Clone, Default)]
pub(super) struct States {
    /// Each term once, in order.
    terms: Vec<T>,
    /// Where each value that [`States::insert`] is given goes.
    order: Vec<usize>,
    /// The word of each term, or zero if nothing is known of it, and then a bit for each that is.
    rows: Rows,
    /// The arrays and maps. A row has their numbers, and `whole` says for which terms.
    others: Vec<Value>,
    numbers: HashMap<Value, u64, Numbered>,
    whole: Vec<bool>,
    /// Where the next row is put together.
    next: Vec<u64>,
}

/// One of the states.
#[derive(Clone, Copy)]
pub(super) struct State<'s> {
    all: &'s States,
    row: &'s [u64],
}

impl State<'_> {
    fn at(&self, k: usize) -> Option<Value> {
        if self.row[self.all.terms.len() + k / 64] >> (k % 64) & 1 == 0 {
            return None;
        }
        Some(if self.all.whole[k] { self.all.others[self.row[k] as usize].clone() } else { Value::Word(self.row[k]) })
    }

    pub fn get(&self, t: T) -> Option<Value> {
        self.at(self.all.terms.binary_search(&t).ok()?)
    }

    fn known(&self) -> impl Iterator<Item = (T, Value)> + '_ {
        self.all.terms.iter().enumerate().filter_map(|(k, t)| Some((*t, self.at(k)?)))
    }

    pub fn env(&self) -> Env {
        self.known().collect()
    }

    /// Makes this state all that `memo` knows.
    pub fn show(&self, memo: &mut Memo) {
        memo.clear();
        let (words, known) = self.row.split_at(self.all.terms.len());
        for (k, (t, word)) in self.all.terms.iter().zip(words).enumerate() {
            if known[k / 64] >> (k % 64) & 1 == 0 {
                continue;
            }
            if self.all.whole[k] {
                memo.put(*t, self.all.others[*word as usize].clone());
            } else {
                memo.put_word(*t, *word);
            }
        }
    }
}

impl States {
    /// None yet, of these terms. If one is there twice, the last value given for it counts.
    pub fn of(order: &[T]) -> Self {
        let mut terms = order.to_vec();
        terms.sort_unstable();
        terms.dedup();
        let order = order.iter().filter_map(|t| terms.binary_search(t).ok()).collect();
        States { whole: vec![false; terms.len()], terms, order, ..States::default() }
    }

    pub fn len(&self) -> usize {
        self.rows.len()
    }

    pub fn get(&self, k: usize) -> State<'_> {
        State { all: self, row: self.rows.row(k) }
    }

    pub fn iter(&self) -> impl Iterator<Item = State<'_>> {
        (0..self.len()).map(|k| self.get(k))
    }

    /// The number of the state with these values, and whether it is new.
    pub fn insert<'v>(&mut self, given: impl Iterator<Item = Option<&'v Value>>) -> (usize, bool) {
        let count = self.terms.len();
        let mut row = std::mem::take(&mut self.next);
        row.clear();
        row.resize(count + count.div_ceil(64), 0);
        for (at, v) in self.order.iter().zip(given) {
            let Some(v) = v else { continue };
            row[count + at / 64] |= 1 << (at % 64);
            row[*at] = match v {
                Value::Word(w) => *w,
                other => {
                    self.whole[*at] = true;
                    self.numbers.get(other).copied().unwrap_or_else(|| {
                        let number = self.others.len() as u64;
                        self.others.push(other.clone());
                        self.numbers.insert(other.clone(), number);
                        number
                    })
                }
            };
        }
        let found = self.rows.find(&row);
        self.next = row;
        found
    }

    /// Takes every state from here on for new, whatever was there before.
    pub fn forget(&mut self) {
        self.rows.forget();
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;
    use std::sync::Arc;

    use super::{States, Value};

    #[test]
    fn keeps_each_state_once_until_told_to_forget() {
        let mut all = States::of(&[7, 3, 5, 3, 9]);
        let word = |n: u64| Some(Value::Word(n));
        let array = |n: u64| Some(Value::Words(Arc::new(BTreeMap::from([(n % 3, n)])), 0));
        let mut add = |n: u64| all.insert([word(n), word(1), None, word(n / 2), array(n % 10)].iter().map(Option::as_ref));
        for n in 0..5000 {
            assert_eq!(add(n), (n as usize, true));
        }
        assert_eq!(add(25), (25, false));
        let state = all.get(25);
        assert_eq!([7, 3, 5, 9].map(|t| state.get(t)), [word(25), word(12), None, array(5)]);
        assert_eq!(state.env().len(), 3);
        assert_eq!(all.others.len(), 10);
        all.forget();
        let again = [word(25), None, None, word(12), array(5)];
        assert_eq!(all.insert(again.iter().map(Option::as_ref)), (5000, true));
        assert_eq!(all.insert(again.iter().map(Option::as_ref)), (5000, false));
        assert_eq!(all.iter().filter(|s| s.get(7) == word(25)).count(), 2);
    }
}
