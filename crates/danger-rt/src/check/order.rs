//! An order of a row's words that puts together what changes together, learned from the first states of a
//! search. A tree shares a node between all states whose words below it are the same, so the fewer
//! different values the words of a node take together, the fewer nodes there are. Any order gives the
//! same states: it only says where in the tree a word lies.

/// How often the search for an order may count the values of some words, which takes under 0.1 ms each
/// time. It keeps the best order it has then. It is no time, as a busy machine would give another order.
const MOST_COUNTS: usize = 1 << 13;

/// What a root of two children, another node and a leaf take, with their places in the tables.
pub(super) const PAIR_BYTES: f64 = 14.0;
pub(super) const NODE_BYTES: f64 = 22.0;
pub(super) const LEAF_BYTES: f64 = 44.0;

/// How much less room for each state is worth a new tree.
const WORTH: f64 = 4.0;

/// The bits of a counter: enough that few of the 65,536 sums that are counted share one.
const BITS: usize = 1 << 18;

/// How many words an order by bytes says the places of.
pub(super) const FEW: usize = 8;

/// Where in the tree each part of a padded row lies: for as many words as the order has, which part each
/// place has. Later words are where they were.
#[derive(Clone, Debug, Default)]
pub(super) enum Order {
    #[default]
    AsItIs,
    Words(Vec<u32>),
    /// For rows so short that a word holds what changes on its own ways.
    Bytes(Box<[u8; FEW * 8]>),
}

impl Order {
    pub fn is_as_it_is(&self) -> bool {
        matches!(self, Order::AsItIs)
    }

    /// How many words it says the places of.
    pub fn len(&self) -> usize {
        match self {
            Order::AsItIs => 0,
            Order::Words(words) => words.len(),
            Order::Bytes(_) => FEW,
        }
    }

    /// Fills `all` with `len` words of a padded row in this order.
    #[inline]
    pub fn put(&self, word: impl Fn(usize) -> u64, len: usize, all: &mut Vec<u64>) {
        all.clear();
        match self {
            Order::AsItIs => {}
            Order::Words(words) => all.extend(words.iter().map(|&at| word(at as usize))),
            Order::Bytes(bytes) => {
                let row: [[u8; 8]; FEW] = std::array::from_fn(|at| word(at).to_le_bytes());
                let row = row.as_flattened();
                all.extend(bytes.as_chunks::<8>().0.iter().map(|places| u64::from_le_bytes(places.map(|at| row[at as usize]))));
            }
        }
        all.extend((self.len()..len).map(word));
    }

    /// Puts the padded row that `put` had over what `row` holds.
    pub fn back(&self, all: &[u64], row: &mut Vec<u64>) {
        row.clear();
        row.extend_from_slice(all);
        match self {
            Order::AsItIs => {}
            Order::Words(words) => words.iter().zip(all).for_each(|(&at, &word)| row[at as usize] = word),
            Order::Bytes(bytes) => {
                let mut few = [0u8; FEW * 8];
                bytes.iter().zip(all.iter().flat_map(|word| word.to_le_bytes())).for_each(|(&at, byte)| few[at as usize] = byte);
                row.iter_mut().zip(few.as_chunks::<8>().0).for_each(|(word, bytes)| *word = u64::from_le_bytes(*bytes));
            }
        }
    }
}

fn mix(x: u64) -> u64 {
    let x = (x ^ (x >> 32)).wrapping_mul(0xd6e8_feb8_6659_fd93);
    let x = (x ^ (x >> 32)).wrapping_mul(0xd6e8_feb8_6659_fd93);
    x ^ (x >> 32)
}

/// Estimates how many different numbers there are, from how many bits of a table their hashes leave unset.
struct Counter {
    bits: Vec<u64>,
    /// How many more counts there may be.
    left: usize,
}

impl Counter {
    fn count(&mut self, numbers: impl Iterator<Item = u64>) -> f64 {
        self.left = self.left.saturating_sub(1);
        self.bits.fill(0);
        for number in numbers {
            let bit = (number.wrapping_mul(0x9e37_79b9_7f4a_7c15) >> (64 - BITS.ilog2())) as usize;
            self.bits[bit / 64] |= 1 << (bit % 64);
        }
        let unset = self.bits.iter().map(|word| word.count_zeros()).sum::<u32>().max(1);
        BITS as f64 * (BITS as f64 / f64::from(unset)).ln()
    }
}

/// Some rows of the same number of words, or of bytes, by word: a hash of each word of each row, so that the
/// sum over some words stands for their values.
pub(super) struct Sample {
    words: Vec<Vec<u64>>,
}

/// Some words, their sum in each row, and how many values they take together.
struct Set {
    words: Vec<u32>,
    sums: Vec<u64>,
    count: f64,
}

impl Sample {
    /// Each row is as many words long.
    pub fn new(width: usize) -> Self {
        Sample { words: vec![Vec::new(); width] }
    }

    pub fn add(&mut self, row: impl IntoIterator<Item = u64>) {
        for (at, (all, word)) in self.words.iter_mut().zip(row).enumerate() {
            all.push(mix(word ^ (at as u64 + 1) << 48));
        }
    }

    fn sums(&self, group: &[u32]) -> Vec<u64> {
        let mut sums = vec![0u64; self.words[0].len()];
        for &at in group {
            sums.iter_mut().zip(&self.words[at as usize]).for_each(|(sum, word)| *sum = sum.wrapping_add(*word));
        }
        sums
    }

    /// The bytes that the leaves and the nodes below the root take in this order. `groups` are the sizes
    /// of what each node of a level below the root holds, in words.
    fn bytes(&self, order: &[u32], leaf: usize, groups: &[usize], counter: &mut Counter) -> f64 {
        let mut all = |size: usize| order.chunks(size).map(|group| counter.count(self.sums(group).into_iter())).sum::<f64>();
        all(leaf) * LEAF_BYTES + groups.iter().filter(|&&size| size > leaf).map(|&size| all(size)).sum::<f64>() * NODE_BYTES
    }

    /// The word of the row that each place of the tree gets, if that is worth it, for leaves of `leaf`
    /// words. `groups` are the sizes of what each child of a root holds, and each node below, the largest
    /// first. `before` is the most that the leaves and the nodes below the roots may take for these rows.
    pub fn order(&self, leaf: usize, groups: &[usize], before: f64) -> Option<Vec<u32>> {
        let mut counter = Counter { bits: vec![0; BITS / 64], left: MOST_COUNTS };
        let mut order: Vec<u32> = (0..self.words.len() as u32).collect();
        let mut whole = order.len();
        for &size in groups {
            for part in order.chunks_mut(whole) {
                self.gather(part, size, &mut counter);
                self.climb(part, size, &mut counter);
            }
            whole = size;
        }
        // Within the smallest groups, words that were neighbors stay so.
        order.chunks_mut(whole).for_each(<[u32]>::sort_unstable);
        let after = self.bytes(&order, leaf, groups, &mut counter);
        (after + WORTH * self.words[0].len() as f64 <= before).then_some(order)
    }

    /// Puts words into groups of `size`, by joining again and again the two sets of words that take the
    /// fewest values more together than apart. `climb` alone does not find words that say the same: a
    /// group has as many values until the last of them leaves it.
    fn gather(&self, order: &mut [u32], size: usize, counter: &mut Counter) {
        let is_still = |at: u32| self.words[at as usize].iter().all(|word| *word == self.words[at as usize][0]);
        let (still, moving): (Vec<u32>, Vec<u32>) = order.iter().partition(|&&at| is_still(at));
        let mut sets: Vec<Set> = moving.into_iter().map(|at| {
            let sums = self.words[at as usize].clone();
            Set { count: counter.count(sums.iter().copied()), words: vec![at], sums }
        }).collect();
        // Each two are counted once, and what each join makes with all others.
        if sets.len() * sets.len() * 3 / 2 > counter.left / 2 {
            return;
        }
        let mut together = |a: &Set, b: &Set| {
            let fits = a.words.len() + b.words.len() <= size;
            if fits { counter.count(a.sums.iter().zip(&b.sums).map(|(x, y)| x.wrapping_add(*y))) } else { f64::INFINITY }
        };
        // What each two would take, with the later one first.
        let mut counts: Vec<Vec<f64>> = (0..sets.len()).map(|b| (0..b).map(|a| together(&sets[a], &sets[b])).collect()).collect();
        loop {
            let more = |a: usize, b: usize| counts[b][a] - sets[a].count - sets[b].count;
            let pairs = (0..sets.len()).flat_map(|b| (0..b).map(move |a| (a, b)));
            let Some((a, b)) = pairs.min_by(|&(a, b), &(c, d)| more(a, b).total_cmp(&more(c, d))).filter(|&(a, b)| counts[b][a].is_finite()) else { break };
            // Sets that can each have a group of their own only join if that takes fewer values.
            if sets.len() <= order.len() / size && more(a, b) >= 0.0 {
                break;
            }
            sets[a].count = counts[b][a];
            let gone = sets.remove(b);
            counts.remove(b);
            for row in counts.iter_mut().skip(b) {
                row.remove(b);
            }
            sets[a].words.extend(gone.words);
            sets[a].sums.iter_mut().zip(gone.sums).for_each(|(sum, more)| *sum = sum.wrapping_add(more));
            for other in (0..sets.len()).filter(|&other| other != a) {
                counts[a.max(other)][a.min(other)] = together(&sets[a], &sets[other]);
            }
        }
        // The largest sets first, each where the most room is, and what does not fit there goes on.
        sets.sort_by_key(|set| std::cmp::Reverse(set.words.len()));
        let mut groups: Vec<Vec<u32>> = vec![Vec::new(); order.len() / size];
        for word in sets.into_iter().map(|set| set.words).chain([still]) {
            let mut rest = &word[..];
            while !rest.is_empty() {
                let group = groups.iter_mut().min_by_key(|group| group.len()).expect("a group");
                let (now, later) = rest.split_at(rest.len().min(size - group.len()));
                group.extend(now);
                rest = later;
            }
        }
        order.copy_from_slice(&groups.concat());
    }

    /// Swaps words between the groups of `size` of these for as long as a swap makes for fewer different
    /// values in all.
    fn climb(&self, order: &mut [u32], size: usize, counter: &mut Counter) {
        let mut sums: Vec<Vec<u64>> = order.chunks(size).map(|group| self.sums(group)).collect();
        let mut counts: Vec<f64> = sums.iter().map(|sums| counter.count(sums.iter().copied())).collect();
        let still: Vec<bool> = self.words.iter().map(|all| all.iter().all(|word| *word == all[0])).collect();
        let is_still = |at: u32| still[at as usize];
        // Words that never change are all alike, so only the first of a group is tried.
        let is_tried = |order: &[u32], at: usize| !is_still(order[at]) || !order[at / size * size..at].iter().any(|&word| is_still(word));
        let pairs = order.len() * order.len();
        let (mut pair, mut since) = (0, 0);
        while since < pairs && counter.left > 0 {
            let (i, j) = (pair / order.len(), pair % order.len());
            (pair, since) = ((pair + 1) % pairs, since + 1);
            let (a, b) = (i / size, j / size);
            if a >= b || is_still(order[i]) && is_still(order[j]) || !is_tried(order, i) || !is_tried(order, j) {
                continue;
            }
            let (x, y) = (&self.words[order[i] as usize], &self.words[order[j] as usize]);
            // An estimate is off by a little, so a swap has to bring more than that.
            let most = (counts[a] + counts[b]) * 0.995;
            let first = counter.count(sums[a].iter().zip(x).zip(y).map(|((sum, x), y)| sum.wrapping_sub(*x).wrapping_add(*y)));
            if first >= most {
                continue;
            }
            let second = counter.count(sums[b].iter().zip(x).zip(y).map(|((sum, x), y)| sum.wrapping_add(*x).wrapping_sub(*y)));
            if first + second >= most {
                continue;
            }
            for (row, (x, y)) in x.iter().zip(y).enumerate() {
                let more = y.wrapping_sub(*x);
                sums[a][row] = sums[a][row].wrapping_add(more);
                sums[b][row] = sums[b][row].wrapping_sub(more);
            }
            (counts[a], counts[b]) = (first, second);
            order.swap(i, j);
            since = 0;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn words_that_change_together_come_to_lie_together() {
        // Words 1, 6, 12, 17, 22 and 30 follow one number and the other odd ones another.
        let one = [1usize, 6, 12, 17, 22, 30];
        let mut sample = Sample::new(32);
        for n in 0..10_000u64 {
            let row: Vec<u64> = (0..32).map(|at| if one.contains(&at) { n % 100 * (at as u64 + 1) } else if at % 2 == 1 { n / 100 + at as u64 } else { 7 }).collect();
            sample.add(row);
        }
        let order = sample.order(4, &[16], 20_000.0 * NODE_BYTES).expect("100 and 100 values, not 10,000");
        let mut sorted = order.clone();
        sorted.sort_unstable();
        assert!(sorted.into_iter().eq(0..32), "each word has one place");
        let half = |at: usize| order.iter().position(|&word| word as usize == at).unwrap() / 16;
        assert!(one.iter().all(|&at| half(at) == half(1)));
        assert!((3..32).step_by(2).filter(|at| !one.contains(at)).all(|at| half(at) != half(1)));
    }

    #[test]
    fn a_row_in_any_order_comes_back() {
        let word = |at: usize| 0x0102_0304_0506_0708u64.wrapping_mul(at as u64 + 3);
        let row: Vec<u64> = (0..20).map(word).collect();
        let mut all = vec![7; 3];
        for order in [Order::AsItIs, Order::Words((0..16).map(|at| at * 5 % 16).collect()), Order::Bytes(Box::new(std::array::from_fn(|at| (at * 27 % 64) as u8)))] {
            order.put(word, 20, &mut all);
            assert_eq!((all.len(), all == row), (20, order.is_as_it_is()));
            assert_eq!(all[16..], row[16..]);
            let mut back = vec![9; 30];
            order.back(&all, &mut back);
            assert_eq!(back, row);
        }
    }

    #[test]
    fn an_order_that_brings_nothing_is_none() {
        let mut sample = Sample::new(32);
        (0..5_000u64).for_each(|n| sample.add(std::array::from_fn::<u64, 32, _>(|at| if at == 3 { n } else { 0 })));
        assert!(sample.order(4, &[16], 5_000.0 * (NODE_BYTES + LEAF_BYTES)).is_none());
    }
}
