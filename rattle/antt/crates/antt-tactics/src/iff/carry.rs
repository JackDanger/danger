// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The evidence of a round of ↔ steps, and the functions that are written from it.

use crate::simp::rounds::Fired;
use crate::tc::Tc;
use antt_values::{Binder, Cx, Labels, Machine, Name, Node, Tm, Val};

/// A type that has changed. Its terms lie in `cx`, whose variables have the types from before the round.
pub struct Step {
    pub cx: Cx,
    pub stood: Val,
    pub left: Tm,
    pub by: By,
    /// it is made of pairs alone, each of which has been held to its type
    pub typed: bool,
}

/// A step, by its place among the steps of the round; `None`: nothing has changed.
pub type Part = Option<usize>;

pub enum By {
    /// An instance: a `pair` of functions whose first leads to what is left (from it, if `turned`), or the proof of a fact.
    /// `beneath`: the steps that a congruence takes in.
    Lemma {
        proof: Tm,
        pair: bool,
        turned: bool,
        fired: Box<Fired>,
        beneath: Vec<usize>,
    },
    /// domain and codomain
    Arrow(Name, Part, Part),
    /// for each field its step; and whether each is bound over the later ones, at the type that stood
    Fields(Labels, Vec<Part>, bool),
    Tail(Tail),
}

/// The fields from `from` on, of `of`, taken as one pair. `into`: how many fields take their place.
#[derive(Clone, Copy)]
pub struct Tail {
    pub from: usize,
    pub of: usize,
    pub into: usize,
    pub step: usize,
}

/// The places that step `k` rewrites, in the order in which their steps were made; a step that stands twice counts once.
pub fn fired(steps: Vec<Step>, k: usize) -> Vec<Fired> {
    let (mut all, mut met) = (Vec::new(), vec![false; steps.len()]);
    met[k] = true;
    // (a step comes after those beneath it)
    for (k, step) in steps.into_iter().enumerate().rev() {
        let beneath = match step.by {
            _ if !met[k] => continue,
            By::Lemma { fired, beneath, .. } => {
                all.push(*fired);
                beneath
            }
            By::Arrow(_, dom, cod) => Vec::from_iter(dom.into_iter().chain(cod)),
            By::Fields(_, parts, _) => Vec::from_iter(parts.into_iter().flatten()),
            By::Tail(tail) => vec![tail.step],
        };
        beneath.into_iter().for_each(|it| met[it] = true);
    }
    all.reverse();
    all
}

/// The function to what step `k` leaves, if `forward`, else from it, as a term of the step's context.
pub fn function(tc: &mut Tc, steps: &[Step], k: usize, forward: bool) -> Tm {
    if let By::Lemma {
        proof,
        pair: true,
        turned,
        ..
    } = steps[k].by
    {
        return half(tc, proof, forward == turned);
    }
    let (x, fixed) = (tc.m.out().var(0), steps[k].cx.depth);
    let mut carry = Carry {
        steps,
        fixed,
        bound: Vec::new(),
    };
    let body = carry.over(tc, Some(k), forward, (x, fixed + 1));
    let x = tc.m.name("x");
    tc.m.out().lam(x, Binder::Term, body)
}

/// A proof of `stood ↔ left`, or, `turned`, of `left ↔ stood`.
pub fn pair(tc: &mut Tc, steps: &[Step], k: usize, turned: bool) -> Tm {
    match steps[k].by {
        By::Lemma {
            proof,
            pair: true,
            turned: its,
            ..
        } if its == turned => proof,
        _ => {
            let both = [!turned, turned].map(|forward| function(tc, steps, k, forward));
            tuple(tc, &both)
        }
    }
}

fn half(tc: &mut Tc, pair: Tm, second: bool) -> Tm {
    let label = tc.m.out().position(second.into());
    tc.mk(Node::Proj(pair, label))
}

pub fn tuple(tc: &mut Tc, fields: &[Tm]) -> Tm {
    let labels = tc.m.out().positions(fields.len());
    tc.mk(Node::Rec(labels, fields))
}

fn fields(tc: &mut Tc, of: Tm, which: std::ops::Range<usize>) -> Vec<Tm> {
    let one = |k| {
        let label = tc.m.out().position(k);
        tc.mk(Node::Proj(of, label))
    };
    which.map(one).collect()
}

/// A term with the depth of its context.
type At = (Tm, u32);

/// What stands for a variable of a step's context; and the type to state, if the term does not tell it.
struct Bound(At, Option<(Cx, Val)>);

/// Writes a function's body. The levels below `fixed` are those of the steps' contexts.
struct Carry<'s> {
    steps: &'s [Step],
    fixed: u32,
    bound: Vec<Bound>,
}

/// A term of a step's context, with what stands for its variables, at depth `to`.
fn moved(m: &mut Machine, (fixed, bound): (u32, &[Bound]), (t, from): At, to: u32) -> Option<Tm> {
    m.deeper();
    m.moved_by(t, [from, to, fixed], &|m, l| {
        let before = (l - fixed) as usize;
        let Bound((term, depth), untold) = *bound.get(before)?;
        let term = m.shift(term, to - depth);
        let Some((cx, ty)) = untold else {
            return Some(term);
        };
        let ty = m.quote(cx, ty);
        let ty = moved(m, (fixed, &bound[..before]), (ty, cx.depth), to)?;
        Some(m.out().mk(Node::The(ty, term)))
    })
}

impl Carry<'_> {
    /// `it` stands for the next variable, whose type `part` may have changed.
    fn binds(&mut self, tc: &Tc, it: At, part: Part) {
        let untold = part.filter(|_| !tc.m.infers(it.0)).map(|k| &self.steps[k]);
        (self.bound).push(Bound(it, untold.map(|part| (part.cx, part.stood))));
    }

    /// What `x` is carried to.
    fn over(&mut self, tc: &mut Tc, part: Part, forward: bool, (x, depth): At) -> Tm {
        tc.m.deeper();
        let Some(step) = part.map(|k| &self.steps[k]) else {
            return x;
        };
        let had = self.bound.len();
        let it = match step.by {
            By::Lemma { pair: false, .. } if forward => tuple(tc, &[]),
            By::Lemma {
                proof,
                pair,
                turned,
                ..
            } => {
                let bound = (self.fixed, &self.bound[..]);
                let proof = moved(tc.m, bound, (proof, step.cx.depth), depth);
                let proof = proof.expect("each variable is bound");
                if !pair {
                    return proof;
                }
                let f = half(tc, proof, forward == turned);
                tc.app(f, &[x])
            }
            By::Arrow(name, dom, cod) => {
                let (f, y, depth) = (tc.m.shift(x, 1), tc.m.out().var(0), depth + 1);
                let given = self.over(tc, dom, !forward, (y, depth));
                match forward {
                    true => self.binds(tc, (given, depth), dom),
                    false => self.binds(tc, (y, depth), None),
                }
                let applied = tc.app(f, &[given]);
                let body = self.over(tc, cod, forward, (applied, depth));
                tc.m.out().lam(name, Binder::Term, body)
            }
            By::Fields(labels, ref parts, bound) => {
                let mut all = Vec::with_capacity(parts.len());
                for (k, &label) in tc.m.terms.labels(labels).iter().enumerate() {
                    let field = tc.mk(Node::Proj(x, label));
                    let carried = self.over(tc, parts[k], forward, (field, depth));
                    all.push(carried);
                    match (bound, forward) {
                        (false, _) => {}
                        (true, true) => self.binds(tc, (field, depth), None),
                        (true, false) => self.binds(tc, (carried, depth), parts[k]),
                    }
                }
                tc.mk(Node::Rec(labels, &all))
            }
            By::Tail(tail) => self.over_a_tail(tc, tail, forward, (x, depth)),
        };
        self.bound.truncate(had);
        it
    }

    fn over_a_tail(&mut self, tc: &mut Tc, tail: Tail, forward: bool, (x, depth): At) -> Tm {
        let Tail { from, of, into, .. } = tail;
        let mut all = fields(tc, x, 0..from);
        (all.iter()).for_each(|&field| self.binds(tc, (field, depth), None));
        if forward {
            let mut pair = fields(tc, x, from..of);
            if pair.len() > 2 {
                pair = vec![pair[0], tuple(tc, &pair[1..])];
            }
            let pair = tuple(tc, &pair);
            let carried = self.over(tc, Some(tail.step), true, (pair, depth));
            match into {
                1 => all.push(carried),
                _ => all.extend(fields(tc, carried, 0..into)),
            }
            return if from == 0 { carried } else { tuple(tc, &all) };
        }
        let given = match (from, &fields(tc, x, from..from + into)[..]) {
            (0, _) => x,
            (_, &[one]) => one,
            (_, spread) => tuple(tc, spread),
        };
        let pair = self.over(tc, Some(tail.step), false, (given, depth));
        all.extend(fields(tc, pair, 0..2));
        if let Some(rest) = all.pop_if(|_| of - from > 2) {
            all.extend(fields(tc, rest, 0..of - from - 1));
        }
        tuple(tc, &all)
    }
}
