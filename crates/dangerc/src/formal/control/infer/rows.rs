//! Distinct rows of words of one length, end to end in one allocation.

use super::directed::Sight;

const NONE: u32 = u32::MAX;

/// Rows in the order in which they came. A search keeps hundreds of thousands, so none has an
/// allocation of its own, and what finds one again is its number.
#[derive(Clone, Default)]
pub(super) struct Rows {
    words: Vec<u64>,
    /// The words of a row.
    size: usize,
    count: usize,
    /// Numbers of rows from `first` on, each at the first free place from the one that its hash names.
    places: Vec<u32>,
    first: usize,
}

impl Rows {
    pub fn len(&self) -> usize {
        self.count
    }

    pub fn row(&self, k: usize) -> &[u64] {
        &self.words[k * self.size..][..self.size]
    }

    pub fn get(&self, k: usize) -> Sight<'_> {
        Sight(self.row(k))
    }

    pub fn iter(&self) -> impl Iterator<Item = Sight<'_>> {
        (0..self.count).map(|k| self.get(k))
    }

    /// Where `row` is, or where it would go.
    fn place(&self, row: &[u64]) -> usize {
        let last = self.places.len() - 1;
        let mut hash = 0u64;
        for word in row {
            hash = (hash.rotate_left(23) ^ word).wrapping_mul(0x9e37_79b9_7f4a_7c15);
        }
        let mut at = (hash >> 32) as usize & last;
        while self.places[at] != NONE && self.row(self.places[at] as usize) != row {
            at = (at + 1) & last;
        }
        at
    }

    fn index(&mut self, places: usize) {
        self.places.clear();
        self.places.resize(places, NONE);
        for k in self.first..self.count {
            let at = self.place(self.row(k));
            self.places[at] = k as u32;
        }
    }

    /// Adds `row` unless it is there, and says whether it was not.
    pub fn insert(&mut self, row: &[u64]) -> bool {
        self.find(row).1
    }

    /// The number of `row`, and whether it had to be added.
    pub fn find(&mut self, row: &[u64]) -> (usize, bool) {
        if self.count == 0 {
            self.size = row.len();
        }
        assert_eq!(self.size, row.len());
        if 4 * (self.count - self.first + 1) > 3 * self.places.len() {
            self.index((2 * self.places.len()).max(16));
        }
        let at = self.place(row);
        if self.places[at] != NONE {
            return (self.places[at] as usize, false);
        }
        self.places[at] = u32::try_from(self.count).expect("fewer rows than numbers for them");
        self.words.extend_from_slice(row);
        self.count += 1;
        (self.count - 1, true)
    }

    /// Takes every row from here on for new, whatever was there before.
    pub fn forget(&mut self) {
        self.places = Vec::new();
        self.first = self.count;
    }

    /// Drops all but the first `count` rows.
    pub fn truncate(&mut self, count: usize) {
        if count < self.count {
            self.count = count;
            self.first = self.first.min(count);
            self.words.truncate(count * self.size);
            self.index(self.places.len());
        }
    }

    /// Gives back the memory that no row uses yet.
    pub fn shrink(&mut self) {
        self.words.shrink_to_fit();
    }
}

#[cfg(test)]
mod tests {
    use super::Rows;

    #[test]
    fn keeps_each_row_once_in_order() {
        let mut rows = Rows::default();
        let row = |n: u64| [n % 97, (n % 89) << 40];
        let mut fresh: Vec<[u64; 2]> = Vec::new();
        for n in (0..20_000).map(|n| n * n) {
            assert_eq!(rows.insert(&row(n)), !fresh.contains(&row(n)));
            if !fresh.contains(&row(n)) {
                fresh.push(row(n));
            }
        }
        assert!(rows.iter().map(|r| r.0).eq(fresh.iter().map(<[u64; 2]>::as_slice)));
        rows.truncate(100);
        rows.shrink();
        assert_eq!(rows.len(), 100);
        assert!(!rows.insert(&fresh[99]));
        assert!(rows.insert(&fresh[100]) && !rows.insert(&fresh[100]));
        assert_eq!(rows.get(100).0, fresh[100]);
    }

    #[test]
    fn a_row_may_have_no_words() {
        let mut rows = Rows::default();
        assert!(rows.insert(&[]) && !rows.insert(&[]));
        assert_eq!(rows.len(), 1);
    }
}
