// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a search has left alone keeps its value for the next.

use crate::Tc;
use antt_values::value::ATOMS;
use antt_values::{Cx, Map, Node, Reach, Set, Tm, Val, View};

/// At most so many values are taken over into one body.
const MOST: usize = 32;

impl Tc<'_, '_> {
    /// `cx` is made from the call's context, and neither `t`, a term of `cx`, nor its value `v` names what `cx` has bound since.
    pub(crate) fn holds_in_the_call(
        &mut self,
        cx: Cx,
        (t, v): (Tm, Val),
        known: &mut Reach,
    ) -> bool {
        let (m, depth) = (&mut *self.m, self.cx.depth);
        let outer = |m: &antt_values::Machine, x| matches!(m.view(x), View::Dim(l) | View::CofVar(l) if l < depth);
        m.is_made_from(cx, self.cx)
            && cx.held() == self.cx.held()
            && !m.terms.mentions(t, 0, cx.depth - depth)
            && m.reach(v, known) <= depth
            && (v.flags() & ATOMS == 0 || m.atoms_in(v).into_iter().all(|x| outer(m, x)))
    }

    /// The body that a search gave, with `x` for its one variable beyond the call's context. Parts that a search left alone keep the values
    /// that it computed (`unchanged`), so that the next search does not pay for them again.
    pub fn left(&mut self, body: Tm, x: Val) -> Val {
        let (terms, mut values, mut numbers) = (self.m.terms, vec![x], Map::default());
        let any = !self.unchanged.is_empty() && !terms.hole(body);
        let mut todo = Vec::from_iter(any.then_some((body, self.cx.depth + 1)));
        let mut seen = Set::default();
        while let Some(it) = todo.pop().filter(|_| numbers.len() < MOST) {
            if let Some(&v) = self.unchanged.get(&it) {
                numbers.entry(it).or_insert_with(|| {
                    values.push(v);
                    values.len() as u32 - 1
                });
            } else if seen.insert(it) {
                self.m.meter.walk(1);
                self.m.holds_beside(2 * size_of_val(&it));
                let from = todo.len();
                todo.extend(terms.kids(it.0).map(|(t, more)| (t, it.1 + more)));
                todo[from..].reverse();
            }
        }
        // (each such part becomes a variable, which is bound inside `x`; a variable stays itself)
        let (more, depth) = (numbers.len() as u32, self.cx.depth + 1);
        let body = match more {
            0 => body,
            _ => self.m.rewrite(body, &mut |m, t, under| {
                if let Node::Var(_) = m.node(t) {
                    return Some(m.shifted(t, more, under));
                }
                let k = numbers.get(&(t, depth + under))?;
                Some(m.out().var(under + more - k))
            }),
        };
        self.m.eval_with(self.cx.env, &values, body)
    }
}
