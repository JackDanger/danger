// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How directly a term connects to the goal: through equal terms, parts and wholes, and the two sides of an order.

use super::Search;
use super::says::{Says, St};
use super::search::{Goal, UNROLLS};
use super::terms::{Head, N};
use antt_values::Map;

/// The distance of a term that has no connection.
pub const FAR: u32 = u32::MAX;

/// The distances as of the last walk from the goal.
#[derive(Default)]
pub struct Distances {
    /// the part of the goal, and whether recursions were being unrolled
    from: Option<(St, bool)>,
    /// how many terms had been read
    read: usize,
    of: Vec<u32>,
}

impl Search<'_, '_, '_> {
    /// The sides of the orders and equations inside the statement, and the types known only as a whole.
    pub fn sides_named(&mut self, it: St) -> Vec<N> {
        let (mut todo, mut all, mut left) = (vec![it], Vec::new(), 64);
        while let Some(it) = todo.pop().filter(|_| left > 0) {
            left -= 1;
            match self.says(it) {
                Says::Le(a, b) | Says::Eq(a, b) => all.extend([a, b]),
                Says::Opaque => all.push(self.type_term(it)),
                _ => todo.extend(self.inner(it)),
            }
        }
        all
    }

    /// The least of these terms' distances.
    pub fn distance(&mut self, goal: Goal, of: &[N]) -> u32 {
        let (it, from) = (&self.distances, (goal.part, self.way.stage.0 == UNROLLS));
        if it.from != Some(from) || of.iter().any(|n| n.0 as usize >= it.read) {
            self.walk_from(from);
        }
        let all = of.iter().map(|n| self.distances.of[n.0 as usize]);
        all.min().unwrap_or(FAR)
    }

    /// A constant, a type, a function's name and a record that has both as fields are no connection.
    fn walk_from(&mut self, goal: (St, bool)) {
        let mut first = self.sides_named(goal.0);
        // (many lengths equal one numeral, which tells nothing of which list to take apart)
        first.retain(|&n| !goal.1 || self.numeral(n).is_none());
        let mut orders = Map::<N, Vec<N>>::default();
        for k in 0..self.facts.all.len() {
            if let Says::Le(a, b) = self.says(self.facts.all[k].says) {
                orders.entry(self.root(a)).or_default().push(b);
                orders.entry(self.root(b)).or_default().push(a);
            }
        }
        let mut of = vec![FAR; self.terms.len()];
        let (mut todo, mut at) = (Vec::from_iter(first.into_iter().map(|n| (n, 0, true))), 0);
        while let Some(&(n, d, up)) = todo.get(at) {
            at += 1;
            let constant = |it| self.fields(it).is_empty() || self.is_a_former(it);
            if of[n.0 as usize] != FAR || d > 0 && self.form(n).is_some_and(constant) {
                continue;
            }
            for m in self.class(n) {
                of[m.0 as usize] = d;
                let (head, kids) = (self.head(m), self.kids(m));
                let function = head == Head::App && self.head(kids[0]) != Head::App;
                let function =
                    function && !matches!(self.head(kids[0]), Head::Elim(_) | Head::Proj(_));
                let down = kids.iter().skip(function.into());
                todo.extend(down.map(|&k| (k, d + 1, !matches!(head, Head::Proj(_)))));
                let whole = |&u: &N| match self.head(u) {
                    Head::Proj(_) => up,
                    Head::Elim(_) => self.kid(u, 0) == m,
                    _ => true,
                };
                todo.extend(self.users_of(m).filter(whole).map(|u| (u, d + 1, true)));
            }
            let beside = orders.get(&self.root(n)).into_iter().flatten();
            todo.extend(beside.map(|&m| (m, d + 1, true)));
        }
        self.toil((todo.len() + self.facts.all.len() + of.len() / 256) as u64);
        let read = of.len();
        self.distances = Distances {
            from: Some(goal),
            read,
            of,
        };
    }
}
