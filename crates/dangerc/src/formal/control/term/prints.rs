//! Names for terms that say what a term is and not when it was made.
//!
//! A search and a later check of its proof make the same terms in another order, so their numbers differ.
//! The trail of a file finds its questions by these names. Two terms that share one only make an entry miss.

use std::collections::HashMap;

use super::{Node, Numbered, Scalar, Sort, Terms, T};

/// Operators whose arguments are kept in the order of their numbers, or that read the same in any order.
const ANY_ORDER: [&str; 9] = ["and", "or", "=", "distinct", "bvadd", "bvmul", "bvand", "bvor", "bvxor"];

#[derive(Clone, Default)]
pub struct Prints {
    of: HashMap<T, u64, Numbered>,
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
    pub fn of(&mut self, terms: &Terms, t: T) -> u64 {
        for (var, name) in &terms.names[self.read..] {
            let times = self.times.entry(name.clone()).or_default();
            *times += 1;
            self.of.insert(*var, mixed(mixed(spelled(name), *times), sorted(terms.sort(*var))));
        }
        self.read = terms.names.len();
        let mut left = vec![t];
        while let Some(&t) = left.last() {
            if self.of.contains_key(&t) {
                left.pop();
                continue;
            }
            let under: &[T] = match &terms.nodes[t as usize].0 {
                Node::App(_, args) => args,
                Node::Constant(a) => std::slice::from_ref(a),
                Node::Lambda(a, b) => &[*a, *b],
                _ => &[],
            };
            let before = left.len();
            left.extend(under.iter().copied().filter(|a| !self.of.contains_key(a)));
            if left.len() == before {
                let print = self.made(terms, t, under);
                self.of.insert(t, print);
                left.pop();
            }
        }
        self.of[&t]
    }

    /// The name of `t` from those of the terms `under` it.
    fn made(&self, terms: &Terms, t: T, under: &[T]) -> u64 {
        let (node, sort) = &terms.nodes[t as usize];
        let mut parts: Vec<u64> = under.iter().map(|a| self.of[a]).collect();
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
        parts.into_iter().fold(mixed(kind, sorted(*sort)), mixed)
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
