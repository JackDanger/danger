//! Names for terms that say what a term is and not when it was made.
//!
//! A search and a later check of its proof make the same terms in another order, so their numbers differ.
//! The trail of a file finds its questions by these names. Two terms that share one only make an entry miss.

use std::collections::HashMap;

use super::{Node, Scalar, Sort, Terms, T};

/// Operators whose arguments are kept in the order of their numbers, or that read the same in any order.
const ANY_ORDER: [&str; 9] = ["and", "or", "=", "distinct", "bvadd", "bvmul", "bvand", "bvor", "bvxor"];

#[derive(Clone, Default)]
pub struct Prints {
    vals: Vec<u64>,
    has: Vec<u64>,
    stack: Vec<T>,
    parts: Vec<u64>,
    /// How many of [`Terms::names`] were read, and how often each name was among them.
    read: usize,
    times: HashMap<String, u64>,
}

/// The same on every machine, unlike the hashes of the standard library.
fn mixed(hash: u64, word: u64) -> u64 {
    let mixed = (hash ^ word).wrapping_mul(0x9e37_79b9_7f4a_7c15);
    mixed ^ (mixed >> 32)
}

fn spelled(text: &str) -> u64 {
    text.bytes().fold(text.len() as u64, |hash, byte| mixed(hash, u64::from(byte)))
}

fn sorted(sort: Sort) -> u64 {
    let scalar = |s: Scalar| match s {
        Scalar::Bv(width) => u64::from(width),
        Scalar::Bool => 0,
        Scalar::Int => 1 << 24,
    };
    match sort {
        Sort::Scalar(s) => scalar(s),
        Sort::Array(s) => 1 << 32 | scalar(s),
        Sort::Map(s) => 2 << 32 | scalar(s),
    }
}

impl Prints {
    #[inline]
    fn get(&self, t: T) -> Option<u64> {
        let idx = t as usize;
        let word = *self.has.get(idx >> 6)?;
        ((word & (1u64 << (idx & 63))) != 0).then(|| self.vals[idx])
    }

    #[inline]
    fn set(&mut self, t: T, val: u64) {
        let idx = t as usize;
        if self.vals.len() <= idx {
            self.vals.resize(idx + 1, 0);
        }
        let w = idx >> 6;
        if self.has.len() <= w {
            self.has.resize(w + 1, 0);
        }
        self.vals[idx] = val;
        self.has[w] |= 1u64 << (idx & 63);
    }

    pub fn of(&mut self, terms: &Terms, t: T) -> u64 {
        if self.read < terms.names.len() {
            for (var, name) in &terms.names[self.read..] {
                let count = {
                    let times = self.times.entry(name.clone()).or_default();
                    *times += 1;
                    *times
                };
                self.set(*var, mixed(mixed(spelled(name), count), sorted(terms.sort(*var))));
            }
            self.read = terms.names.len();
        }
        if let Some(v) = self.get(t) {
            return v;
        }
        self.stack.clear();
        self.stack.push(t);
        while let Some(&cur) = self.stack.last() {
            if self.get(cur).is_some() {
                self.stack.pop();
                continue;
            }
            let under: &[T] = match &terms.nodes[cur as usize].0 {
                Node::App(_, args) => args,
                Node::Constant(a) => std::slice::from_ref(a),
                Node::Lambda(a, b) => &[*a, *b],
                _ => &[],
            };
            let before = self.stack.len();
            for &a in under {
                if self.get(a).is_none() {
                    self.stack.push(a);
                }
            }
            if self.stack.len() == before {
                let print = Self::made(terms, &self.vals, &mut self.parts, cur, under);
                self.set(cur, print);
                self.stack.pop();
            }
        }
        self.vals[t as usize]
    }

    /// The name of `t` from those of the terms `under` it.
    fn made(terms: &Terms, vals: &[u64], parts: &mut Vec<u64>, t: T, under: &[T]) -> u64 {
        let (node, sort) = &terms.nodes[t as usize];
        parts.clear();
        parts.extend(under.iter().map(|&a| vals[a as usize]));
        let kind = match node {
            Node::Bool(b) => u64::from(*b),
            Node::Bv(_, value) => mixed(2, *value),
            Node::Int(value) => mixed(6, *value as u64 ^ ((*value as u128 >> 64) as u64)),
            Node::Var(name) => spelled(name),
            Node::App(op, _) => {
                if ANY_ORDER.contains(&op.as_str()) {
                    parts.sort_unstable();
                }
                mixed(3, spelled(op))
            }
            Node::Constant(_) => 4,
            Node::Lambda(..) => 5,
        };
        parts.iter().copied().fold(mixed(kind, sorted(*sort)), mixed)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_name_does_not_depend_on_when_a_term_was_made() {
        let word = Sort::Scalar(Scalar::Bv(64));
        let sum = |late: bool, swapped: bool| {
            let mut terms = Terms::default();
            if late {
                terms.fresh("other", word);
            }
            let (first, second) = if swapped { ("y", "x") } else { ("x", "y") };
            let (a, b) = (terms.fresh(first, word), terms.fresh(second, word));
            let (x, y) = if swapped { (b, a) } else { (a, b) };
            let three = terms.bv(64, 3);
            let (all, less) = (terms.app("bvadd", &[a.min(b), a.max(b)], word), terms.app("bvult", &[x, three], super::super::BOOL));
            let turned = terms.app("bvult", &[y, three], super::super::BOOL);
            let mut prints = Prints::default();
            [all, less, turned].map(|t| prints.of(&terms, t))
        };
        assert_eq!(sum(false, false), sum(true, true));
        let [_, less, turned] = sum(false, false);
        assert_ne!(less, turned);
    }
}
