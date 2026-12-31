//! What a claim says of the ranges of its words, where it multiplies params. The solver turns a
//! product of two unknown 64-bit words into a circuit that it seldom gets through. How large the
//! factors can be often settles the claim, or says that the product does not wrap. A product that is
//! a known number has few factors, and they are found by arithmetic.

use std::collections::BTreeMap;

use super::super::term::{Set, Sort, Scalar, Terms, T};

/// The most pairs of factors to try.
const PAIRS: usize = 4096;
/// How often each statement narrows the words of the others.
const PASSES: usize = 3;

/// The least and the greatest value of a word without its sign, or of a bool as 0 and 1.
pub type Range = (u64, u64);

fn mask(width: u32) -> u64 {
    if width >= 64 { u64::MAX } else { (1 << width) - 1 }
}

/// Ranges of some words, under assumptions.
#[derive(Clone, Default)]
pub struct Ranges {
    known: BTreeMap<T, Range>,
    /// The assumptions exclude each other.
    pub impossible: bool,
}

impl Ranges {
    /// The ranges that words have if every one of `all` is true.
    pub fn under(terms: &Terms, within: &[(T, Range)], all: &[T]) -> Self {
        let mut out = Ranges::default();
        for (t, range) in within {
            out.narrow(terms, *t, *range);
        }
        for _ in 0..PASSES {
            for t in all {
                out.assume(terms, *t, true);
            }
        }
        out
    }

    fn narrow(&mut self, terms: &Terms, t: T, (lo, hi): Range) {
        let now = self.of(terms, t);
        let range = (now.0.max(lo), now.1.min(hi));
        if range.0 > range.1 {
            self.impossible = true;
        } else if range != now {
            self.known.insert(t, range);
            if let Some((op, [a])) = terms.applied(t) {
                if op.starts_with("(_ zero_extend") {
                    self.narrow(terms, *a, range);
                }
            }
        }
    }

    fn assume(&mut self, terms: &Terms, t: T, holds: bool) {
        if self.impossible {
            return;
        }
        if let Some(is) = terms.as_bool(t) {
            self.impossible |= is != holds;
            return;
        }
        let Some((op, args)) = terms.applied(t) else { return };
        match (op, args, holds) {
            ("not", [a], _) => self.assume(terms, *a, !holds),
            ("and", all, true) | ("or", all, false) => all.iter().for_each(|a| self.assume(terms, *a, holds)),
            ("bvult", [a, b], true) | ("bvule", [b, a], false) => {
                let (x, y) = (self.of(terms, *a), self.of(terms, *b));
                if x.0 >= y.1 {
                    self.impossible = true;
                    return;
                }
                self.narrow(terms, *a, (0, y.1 - 1));
                self.narrow(terms, *b, (x.0 + 1, u64::MAX));
            }
            ("bvule", [a, b], true) | ("bvult", [b, a], false) => {
                let (x, y) = (self.of(terms, *a), self.of(terms, *b));
                self.narrow(terms, *a, (0, y.1));
                self.narrow(terms, *b, (x.0, u64::MAX));
            }
            ("=", [a, b], true) if terms.is_word(*a) => {
                let (x, y) = (self.of(terms, *a), self.of(terms, *b));
                self.narrow(terms, *a, y);
                self.narrow(terms, *b, x);
            }
            _ => {}
        }
    }

    pub fn of(&self, terms: &Terms, t: T) -> Range {
        self.seen(terms, t, &mut BTreeMap::new())
    }

    fn seen(&self, terms: &Terms, t: T, seen: &mut BTreeMap<T, Range>) -> Range {
        if let Some(range) = seen.get(&t) {
            return *range;
        }
        let (lo, hi) = self.computed(terms, t, seen);
        let range = match self.known.get(&t) {
            Some(known) if known.0.max(lo) <= known.1.min(hi) => (known.0.max(lo), known.1.min(hi)),
            _ => (lo, hi),
        };
        seen.insert(t, range);
        range
    }

    fn computed(&self, terms: &Terms, t: T, seen: &mut BTreeMap<T, Range>) -> Range {
        if let Some(b) = terms.as_bool(t) {
            return (u64::from(b), u64::from(b));
        }
        let Sort::Scalar(scalar) = terms.sort(t) else { return (0, u64::MAX) };
        if scalar == Scalar::Int {
            return (0, u64::MAX);
        }
        let top = if let Scalar::Bv(w) = scalar { mask(w) } else { 1 };
        if let Some(n) = terms.as_bv(t) {
            return (n, n);
        }
        let Some((op, args)) = terms.applied(t) else { return (0, top) };
        let args: Vec<Range> = match args.iter().all(|a| matches!(terms.sort(*a), Sort::Scalar(_))) {
            true => args.iter().map(|a| self.seen(terms, *a, seen)).collect(),
            false => return (0, top),
        };
        let truth = |yes: bool, no: bool| (u64::from(yes), u64::from(!no));
        let fits = |lo: Option<u64>, hi: Option<u64>| match (lo, hi) {
            (Some(lo), Some(hi)) if hi <= top => (lo, hi),
            _ => (0, top),
        };
        match (op, &args[..]) {
            ("not", [a]) => (1 - a.1, 1 - a.0),
            ("and", all) => (all.iter().map(|a| a.0).min().unwrap_or(1), all.iter().map(|a| a.1).min().unwrap_or(1)),
            ("or", all) => (all.iter().map(|a| a.0).max().unwrap_or(0), all.iter().map(|a| a.1).max().unwrap_or(0)),
            ("=", [a, b]) => truth(a.0 == a.1 && a == b, a.1 < b.0 || b.1 < a.0),
            ("bvult", [a, b]) => truth(a.1 < b.0, a.0 >= b.1),
            ("bvule", [a, b]) => truth(a.1 <= b.0, a.0 > b.1),
            ("ite", [c, a, b]) => match c {
                (1, 1) => *a,
                (0, 0) => *b,
                _ => (a.0.min(b.0), a.1.max(b.1)),
            },
            ("bvadd", [a, b]) => fits(a.0.checked_add(b.0), a.1.checked_add(b.1)),
            ("bvsub", [a, b]) if a.0 >= b.1 => (a.0 - b.1, a.1 - b.0),
            ("bvmul", [a, b]) => fits(a.0.checked_mul(b.0), a.1.checked_mul(b.1)),
            ("bvudiv", [a, b]) if b.0 > 0 => (a.0 / b.1, a.1 / b.0),
            ("bvurem", [a, b]) if a.1 < b.0 => *a,
            ("bvurem", [a, b]) => (0, if b.0 > 0 { a.1.min(b.1 - 1) } else { a.1 }),
            ("bvand", [a, b]) => (0, a.1.min(b.1)),
            ("bvor", [a, b]) => (a.0.max(b.0), (a.1 | b.1).checked_add(1).and_then(u64::checked_next_power_of_two).map_or(top, |n| (n - 1).min(top))),
            ("bvlshr", [a, (n, m)]) if n == m => if *n < 64 { (a.0 >> n, a.1 >> n) } else { (0, 0) },
            ("bvlshr", [a, _]) => (0, a.1),
            ("bvshl", [a, (n, m)]) if n == m && *n < 64 => {
                let grown = |x: u64| u64::try_from(u128::from(x) << n).ok();
                fits(grown(a.0), grown(a.1))
            }
            (op, [a]) if op.starts_with("(_ zero_extend") || op.starts_with("(_ extract") && op.ends_with(" 0)") && a.1 <= top => *a,
            _ => (0, top),
        }
    }

    /// What is true of the products in `all` under the assumptions, as the solver reads it.
    pub fn lemmas(&self, terms: &Terms, all: &[T]) -> Vec<String> {
        let mut out = Vec::new();
        for (t, a, b) in products(terms, all) {
            let (x, y) = (self.of(terms, a), self.of(terms, b));
            let width = terms.width(t);
            if x.1.checked_mul(y.1).is_none_or(|most| most > mask(width)) {
                continue;
            }
            let word = |n: u64| format!("(_ bv{n} {width})");
            let [said, left, right] = [t, a, b].map(|t| terms.text(t));
            let (lo, hi) = self.of(terms, t);
            out.push(format!("(and (bvule {} {said}) (bvule {said} {}))", word(lo), word(hi)));
            if lo != hi || lo == 0 {
                continue;
            }
            let inside = |n: u64, r: Range| r.0 <= n && n <= r.1;
            let pairs: Vec<u64> = divisors(lo).into_iter().filter(|d| inside(*d, x) && inside(lo / d, y)).collect();
            if pairs.len() <= PAIRS {
                let each: Vec<String> = pairs.iter().map(|d| format!("(and (= {left} {}) (= {right} {}))", word(*d), word(lo / d))).collect();
                out.push(format!("(or false {})", each.join(" ")));
            }
        }
        out
    }
}

/// The products of two unknown words below `all`, each with its factors.
pub fn products(terms: &Terms, all: &[T]) -> Vec<(T, T, T)> {
    let (mut seen, mut out, mut left) = (Set::default(), Vec::new(), all.to_vec());
    while let Some(t) = left.pop() {
        if !seen.insert(t) {
            continue;
        }
        let Some((op, args)) = terms.applied(t) else { continue };
        if let ("bvmul", [a, b]) = (op, args) {
            if terms.as_bv(*a).is_none() && terms.as_bv(*b).is_none() {
                out.push((t, *a, *b));
            }
        }
        left.extend(args);
    }
    out.sort_unstable();
    out
}

fn times(a: u64, b: u64, m: u64) -> u64 {
    (u128::from(a) * u128::from(b) % u128::from(m)) as u64
}

fn power(mut a: u64, mut n: u64, m: u64) -> u64 {
    let mut out = 1 % m;
    while n > 0 {
        if n & 1 == 1 {
            out = times(out, a, m);
        }
        a = times(a, a, m);
        n >>= 1;
    }
    out
}

/// Miller and Rabin's test. These bases decide it for every 64-bit number.
fn is_prime(n: u64) -> bool {
    const BASES: [u64; 12] = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37];
    if n < 2 || BASES.contains(&n) {
        return n >= 2;
    }
    if BASES.iter().any(|p| n.is_multiple_of(*p)) {
        return false;
    }
    let twos = (n - 1).trailing_zeros();
    BASES.iter().all(|a| {
        let mut x = power(*a, (n - 1) >> twos, n);
        if x == 1 || x == n - 1 {
            return true;
        }
        (1..twos).any(|_| {
            x = times(x, x, n);
            x == n - 1
        })
    })
}

/// A factor of the composite `n`, by Pollard's rho.
fn factor(n: u64) -> u64 {
    if n.is_multiple_of(2) {
        return 2;
    }
    let common = |mut a: u64, mut b: u64| {
        while b > 0 {
            (a, b) = (b, a % b);
        }
        a
    };
    let next = |x: u64, c: u64| ((u128::from(times(x, x, n)) + u128::from(c)) % u128::from(n)) as u64;
    (1..)
        .find_map(|c| {
            let (mut slow, mut fast) = (2, 2);
            loop {
                slow = next(slow, c);
                fast = next(next(fast, c), c);
                match common(slow.abs_diff(fast), n) {
                    1 => {}
                    all if all == n => return None,
                    found => return Some(found),
                }
            }
        })
        .unwrap()
}

/// Every divisor of `n`, which is not 0, smallest first.
pub fn divisors(n: u64) -> Vec<u64> {
    let (mut left, mut primes) = (vec![n], BTreeMap::<u64, u32>::new());
    while let Some(n) = left.pop() {
        if is_prime(n) {
            *primes.entry(n).or_default() += 1;
        } else if n > 1 {
            let found = factor(n);
            left.extend([found, n / found]);
        }
    }
    let mut out = vec![1];
    for (prime, times) in primes {
        let smaller = out.clone();
        let mut power = 1;
        for _ in 0..times {
            power *= prime;
            out.extend(smaller.iter().map(|d| d * power));
        }
    }
    out.sort_unstable();
    out
}

#[cfg(test)]
mod tests {
    use super::super::super::term::{Env, Value};
    use super::*;

    #[test]
    fn divisors_are_all_there() {
        for n in 1..3000u64 {
            assert_eq!(divisors(n), (1..=n).filter(|d| n % d == 0).collect::<Vec<u64>>(), "{n}");
        }
        assert_eq!(divisors(9_223_372_036_854_775_783), [1, 9_223_372_036_854_775_783]);
        assert_eq!(divisors(4_294_967_291 * 4_294_967_279), [1, 4_294_967_279, 4_294_967_291, 4_294_967_291 * 4_294_967_279]);
        assert_eq!(divisors(4_294_967_291 * 4_294_967_291).len(), 3);
        assert_eq!(divisors(u64::MAX).len(), 128);
        assert_eq!(divisors(1 << 63).len(), 64);
    }

    /// Whatever two bytes a term reads, its value is in the range that is computed for it from theirs,
    /// and assumptions that are true leave the bytes where they are.
    #[test]
    fn every_value_is_in_its_range() {
        let mut roll = 88_172_645_463_325_252u64;
        let mut dice = |n: usize| {
            roll ^= roll << 13;
            roll ^= roll >> 7;
            roll ^= roll << 17;
            (roll >> 11) as usize % n
        };
        let mut narrowed = 0;
        for round in 0..400 {
            let mut terms = Terms::default();
            let (a, b) = (terms.fresh("a", Sort::Scalar(Scalar::Bv(8))), terms.fresh("b", Sort::Scalar(Scalar::Bv(8))));
            let mut words = vec![a, b, terms.bv(8, 3), terms.bv(8, 15), terms.bv(8, 200), terms.bv(8, 0)];
            let mut truths: Vec<T> = Vec::new();
            for _ in 0..14 {
                let (x, y) = (words[dice(words.len())], words[dice(words.len())]);
                match dice(5) {
                    0 | 1 => {
                        let ops = ["bvadd", "bvsub", "bvmul", "bvudiv", "bvurem", "bvand", "bvor", "bvxor", "bvshl", "bvlshr", "bvashr"];
                        words.push(terms.bin(ops[dice(ops.len())], x, y));
                    }
                    2 if !truths.is_empty() => {
                        let c = truths[dice(truths.len())];
                        words.push(terms.ite(c, x, y));
                    }
                    3 if truths.len() > 1 => {
                        let (p, q) = (truths[dice(truths.len())], truths[dice(truths.len())]);
                        let q = terms.not(q);
                        truths.push(if dice(2) == 0 { terms.and(&[p, q]) } else { terms.or(&[p, q]) });
                    }
                    _ => truths.push(match dice(4) {
                        0 => terms.eq(x, y),
                        n => terms.cmp(["bvult", "bvule", "bvslt"][n - 1], x, y),
                    }),
                }
                let last = *words.last().unwrap();
                let wide = terms.resize(last, 16, dice(2) == 0);
                words.push(terms.resize(wide, 8, false));
            }
            let box_a = (dice(100) as u64, 100 + dice(156) as u64);
            let within = [(a, box_a), (b, (0, dice(256) as u64))];
            let given: Vec<T> = (0..dice(3)).filter_map(|_| truths.get(dice(truths.len().max(1))).copied()).collect();
            let ranges = Ranges::under(&terms, &within, &given);
            let all: Vec<T> = words.iter().chain(&truths).copied().collect();
            let found: Vec<Range> = all.iter().map(|t| ranges.of(&terms, *t)).collect();
            narrowed += found.iter().zip(&all).filter(|(r, t)| r.0 != r.1 && terms.is_word(**t) && **r != (0, 255)).count();
            for x in (box_a.0..=box_a.1).step_by(3) {
                for y in (0..=within[1].1.1).step_by(5) {
                    let mut env: Env = [(a, Value::Word(x)), (b, Value::Word(y))].into_iter().collect();
                    let mut value = |t: T| terms.value(t, &mut env, &mut Value::zero).word();
                    if !given.iter().all(|t| value(*t) == 1) {
                        continue;
                    }
                    assert!(!ranges.impossible, "round {round}: {x} and {y} are possible");
                    for (t, (lo, hi)) in all.iter().zip(&found) {
                        let v = value(*t);
                        assert!((*lo..=*hi).contains(&v), "round {round}: {} is {v} at {x} and {y}, outside of {lo}..={hi}", terms.text(*t));
                    }
                }
            }
        }
        assert!(narrowed > 1000, "too few ranges say anything: {narrowed}");
    }
}
