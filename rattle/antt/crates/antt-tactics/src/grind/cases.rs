// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The cases of a split: what each binds and knows, and the proof that is made of theirs.

use super::facts::From;
use super::plain::no_value;
use super::proof::{Case, Cases, Of, P, Pf, Under, V};
use super::says::St;
use super::search::Goal;
use super::splits::{Next, Split};
use super::sums::added_up;
use super::terms::{Brought, N};
use super::told::Count;
use super::{Search, Stop, Try};
use crate::omega::kit::K;
use crate::omega::write::{Exs, Node as Ex};
use antt_values::cube::INDICES;
use antt_values::{ConId, Lenv, Name, Scope, Val, View};
use std::rc::Rc;

/// The count of splits in a search, and how deep they may nest.
const SPLITS: u64 = 600;
const DEPTH: u64 = 60;
/// The steps in which to see that a record asks for no value.
const A_LOOK: u64 = 5_000;
/// All cases of a round as a number, of which each case has its part.
pub const WHOLE: u64 = 1 << 60;
/// From so many cases on, a split takes long in any order.
const WIDE: u64 = 32;

/// A split as it is made.
#[derive(Clone)]
pub enum Shape {
    /// the eliminator of `ty` at `on`; with a term, each case knows that it is the constructor at the fields
    Data {
        on: P,
        ty: Val,
        term: Option<N>,
        sum: Option<St>,
        cons: Vec<u32>,
    },
    Order(N, N),
    Equal(N, N),
}

/// A case that has been entered.
#[derive(Clone)]
pub struct Step {
    pub place: Under,
    /// what it binds: an order or an equation; or the fields, the equations of the indices, and last that of the term if there is one
    pub vars: Rc<[V]>,
    pub gives: Gives,
    pub of: Split,
    pub k: usize,
}

/// What another case has to know to stand in for this one.
#[derive(Clone)]
pub enum Gives {
    Form(N, ConId),
    Says(Rc<[St]>),
    /// it has to be a case of the same split
    Itself,
}

/// How to prove part number k, and the whole from the proofs of the parts.
pub type Parts<'x, S> = (
    &'x dyn Fn(&mut S, usize) -> Try<P>,
    &'x dyn Fn(&mut S, Vec<P>) -> P,
);
pub type Closes<'x, S> = &'x mut dyn FnMut(&mut S) -> Try<P>;

impl Shape {
    pub fn len(&self) -> usize {
        match self {
            Shape::Data { cons, .. } => cons.len(),
            _ => 2,
        }
    }
}

impl Search<'_, '_, '_> {
    /// Proves the goal in each case, with all means.
    pub fn split(&mut self, it: Split, goal: Goal) -> Try<P> {
        self.probe();
        self.split_so(it, goal, true)
    }

    /// `branches`: more than one case may stay open, so the split counts.
    pub fn split_so(&mut self, it: Split, goal: Goal, branches: bool) -> Try<P> {
        self.probe();
        if branches {
            self.used.splits += 1;
            let too_deep = self.is_too_deep();
            let few = (1..self.used.splits).contains(&self.way.last_split.0)
                || self.tries == 0 && self.steps() > self.round.1 && !self.gets_on();
            if too_deep || few || self.used.splits > self.most(SPLITS) {
                self.met.wants.wide |= self.tries == 0 && self.may_fit_wider();
                return Err(Stop::Count(Count::Splits { too_deep }));
            }
        }
        let (cases, made) = (
            self.shape(it, goal.is).len().max(1) as u64,
            self.used.splits,
        );
        self.in_each_case(it, (goal.is, true), &mut |s| {
            s.way.depth.0 += u64::from(branches);
            s.tries_wait_again();
            if branches {
                let (k, [done, part]) = (s.way.path.last().expect("a case").k, *s.way.done.get());
                s.way.wide.0 |= part == WHOLE && cases >= WIDE;
                // (a sum whose other sides closed with no split has not branched; but a lemma may feed itself by such sums)
                let given = |by| !matches!(s.proofs.row(by).is, Pf::App(..));
                let last = k > 0 && k as u64 + 1 == cases;
                let last = last && matches!(it, Split::Sum(_, by) if given(by));
                let alone = u64::from(last && s.used.splits == made);
                (s.way.alone.0, s.used.splits) = (s.way.alone.0 + alone, s.used.splits - alone);
                let part = part / cases;
                s.way.done.set([done + k as u64 * part, part]);
            }
            let p = s.close(goal)?;
            Ok(s.teaches(goal, p))
        })
    }

    /// At the pace since it was last asked, the cases that are left take no more than eight times as long; or, under a first split of
    /// many cases, no more than half the steps that are left. Then the round is given as much again as it has taken.
    fn gets_on(&mut self) -> bool {
        let (done, took) = (self.way.done.get()[0], self.steps() - self.round.0);
        let since = done.saturating_sub(std::mem::replace(&mut self.round.2, done));
        let times = (self.until.saturating_sub(self.steps()) / took.max(1)).max(8);
        let on = since >= (WHOLE - done) / if self.way.wide.0 { times } else { 8 };
        self.round.1 += u64::from(on) * took;
        on
    }

    pub fn is_too_deep(&mut self) -> bool {
        let too_deep = !self.ground && self.way.depth.0 - self.way.alone.0 >= self.tc.more(DEPTH);
        if too_deep {
            self.cut(Count::Splits { too_deep });
        }
        too_deep
    }

    /// A case that is proved without what the split gave proves the goal alone.
    /// `searches`: its cases tell something of its term, so it is noted as having served.
    pub fn in_each_case(
        &mut self,
        it: Split,
        (goal, searches): (St, bool),
        close: Closes<Self>,
    ) -> Try<P> {
        self.probe();
        let ty = self.ty(goal);
        let (shape, mut each) = (self.shape(it, goal), Vec::new());
        for k in 0..shape.len() {
            let (step, p) = self.under(|s, place| {
                let step = s.enter(it, &shape, k, place)?;
                Ok((step, close(s)?))
            })?;
            if !self.proofs.names(p, step.place) {
                return Ok(p);
            }
            each.push((step, p));
        }
        if searches {
            self.note_served(it);
        }
        Ok(self.by_each_case(&shape, ty, each))
    }

    /// Proves `whole` from so many parts, each from the same facts. The records that one part has opened, the splits that it has left
    /// with one case and the split that it needed serve those after it.
    pub fn part_by_part(
        &mut self,
        whole: St,
        parts: usize,
        mut done: Vec<P>,
        how: Parts<Self>,
    ) -> Try<P> {
        self.probe();
        let goal = Goal {
            is: whole,
            part: whole,
        };
        let any = |s: &mut Self| {
            let (cx, ty, kit) = (s.cx, s.ty(whole), &s.kit);
            s.how.means.unread && s.tc.a_look(A_LOOK, |tc| no_value(tc, kit, cx, ty)) == Some(true)
        };
        let shares = (self.learns(goal) || any(self)) && !self.witnesses.unopened.0;
        while done.len() < parts {
            let mut next = Next::More;
            while shares && !done.is_empty() && matches!(next, Next::More) {
                self.settle()?;
                let due = self.facts.opened.at() < self.of_splits.opened;
                next = match self.clash() {
                    Some(no) => Next::Proved(self.absurd(no, self.ty(whole))),
                    None if let Some(p) = self.at_hand(whole) => Next::Proved(p),
                    None if due && self.open_a_layer()? || self.invert_matches()? => Next::More,
                    None if self.conclude()? => Next::More,
                    None => (self.with_no_branch(goal, true).err()).unwrap_or(Next::Nothing),
                };
            }
            if shares && matches!(next, Next::Nothing) && parts - done.len() > 1 {
                next = (self.the_last_that_served()).map_or(next, |it| Next::Split(it, true));
            }
            match next {
                Next::Proved(p) => return Ok(p),
                Next::Split(it, branches) => {
                    self.way.depth.0 += u64::from(branches);
                    let rest = &mut |s: &mut Self| s.part_by_part(whole, parts, done.clone(), how);
                    return self.in_each_case(it, (whole, true), rest);
                }
                _ => done.push(self.under(|s, _| how.0(s, done.len()))?),
            }
        }
        Ok(how.1(self, done))
    }

    /// For a goal above `Type 0`, numbers are split by `compare`.
    pub fn shape(&mut self, it: Split, goal: St) -> Shape {
        let (on, ty, term, sum) = match it {
            Split::Order(a, b) if self.is_small(goal) => return Shape::Order(a, b),
            Split::Equal(a, b) if self.is_small(goal) => return Shape::Equal(a, b),
            Split::Order(a, b) | Split::Equal(a, b) => {
                let n = self.compare(a, b);
                self.see(n);
                (self.term(n), self.type_head(n), Some(n), None)
            }
            Split::Term(n) => (self.term(n), self.type_head(n), Some(n), None),
            Split::Family(says, by) => (by, self.former(says), None, None),
            Split::Sum(says, by) => {
                let ty = self.former(says);
                let term = match self.proofs.row(by).is {
                    Pf::Val(v, _) => Some(self.read(v, ty)).filter(|&n| self.is_seen(n)),
                    _ => None,
                };
                (by, ty, term, Some(says))
            }
        };
        let View::Data(d, sort, ..) = self.view(ty) else {
            unreachable!("data")
        };
        let own = (self.tc.m.data(d).cons.iter().zip(0..)).filter(|it| it.0.sort == sort);
        let cons = own.map(|it| it.1).collect();
        Shape::Data {
            on,
            ty,
            term,
            sum,
            cons,
        }
    }

    /// `a < b`.
    pub fn below(&mut self, a: N, b: N) -> St {
        let more = self.suc(a);
        self.order(more, b)
    }

    /// Binds what case `k` gives, and takes it in as facts.
    pub fn enter(&mut self, of: Split, shape: &Shape, k: usize, place: Under) -> Try<Step> {
        let (mut vars, mut values) = (Vec::new(), Vec::new());
        let gives = match *shape {
            Shape::Order(a, b) | Shape::Equal(a, b) => {
                let says = match (shape, k) {
                    (Shape::Order(..), 0) => self.order(a, b),
                    (Shape::Order(..), _) => self.below(b, a),
                    _ => self.equation(a, b),
                };
                let denied = matches!((shape, k), (Shape::Equal(..), 1));
                let says = if denied { self.denial(says) } else { says };
                vars.push(self.bind(place, Name(0), self.ty(says)).0);
                Gives::Says([says].into())
            }
            Shape::Data {
                ty,
                term,
                sum,
                ref cons,
                ..
            } => {
                let data = self.tc.m.data(antt_values::DataId(self.tc.m.aux(ty)));
                let c = ConId(data.first_con.0 + cons[k]);
                let con = &data.cons[cons[k] as usize];
                for j in 0..con.fields.len() {
                    let of = self.tc.m.entry_type(ty, cons[k], j, |_, i| values[i]);
                    let (x, v) = self.bind(place, con.names[j], of);
                    vars.push(x);
                    values.push(v);
                }
                let at = Scope::empty(Lenv::of(self.tc.m.part(ty, 0)));
                let at = self.tc.m.push_all(at, self.tc.m.params(ty).iter());
                let indices = self.tc.m.indices(ty);
                for (j, &to) in data.info().cons[cons[k] as usize].target.iter().enumerate() {
                    let of = self.tc.m.entry_type(ty, INDICES, j, |_, i| indices.get(i));
                    let to = self.tc.m.eval_with(at, &values, to);
                    let [from, to] = [indices.get(j), to].map(|v| self.read(v, of));
                    let says = self.equation(from, to);
                    vars.push(self.bind(place, Name(0), self.ty(says)).0);
                }
                match (term, sum) {
                    (Some(n), _) => Gives::Form(n, c),
                    (_, Some(sum)) => self.sides(sum)[k]
                        .clone()
                        .map_or(Gives::Itself, Gives::Says),
                    _ => Gives::Itself,
                }
            }
        };
        let facts = vars.len();
        if let (Gives::Form(n, c), Shape::Data { ty, .. }) = (&gives, shape) {
            self.note_split(*n);
            let chain = match self.how.means.flat_cases {
                true => self.node(*n).chain.max(1),
                false => self.node(*n).chain.saturating_add(1),
            };
            self.terms.brought = Brought {
                chain,
                by_the_text: false,
                tall: 0,
            };
            let value = self.tc.m.con_value(*c, &values);
            let value = self.read(value, *ty);
            let says = self.equation(*n, value);
            let (e, _) = self.bind(place, Name(0), self.ty(says));
            let p = self.variable(e);
            let p = self.as_path(p, *n, value);
            self.see(value);
            for field in self.fields(value).to_vec() {
                self.splits.field_of.insert(field, *n);
            }
            self.join(p);
            vars.push(e);
        }
        let step = Step {
            place,
            vars: vars.into(),
            gives,
            of,
            k,
        };
        self.way.path.push(step.clone());
        for &x in &step.vars[..facts] {
            let (says, by) = (self.stated(self.proofs.var(x).ty), self.variable(x));
            self.know(says, by, From::Case)?;
        }
        Ok(step)
    }

    /// The proof of `goal`, from one in each case.
    pub fn by_each_case(&mut self, shape: &Shape, goal: Val, each: Vec<(Step, P)>) -> P {
        let Shape::Data { on, ty, term, .. } = *shape else {
            let both =
                [0, 1].map(|k| self.lam(each[k].0.place, &each[k].0.vars, each[k].1, Of::Untold));
            return match *shape {
                Shape::Order(a, b) => self.le_cases(a, b, goal, both),
                Shape::Equal(a, b) => self.by_equality(a, b, goal, both),
                Shape::Data { .. } => unreachable!(),
            };
        };
        let indices = self.tc.m.indices(ty).len();
        let case = |(step, body): (Step, P)| {
            let mut fields = step.vars.to_vec();
            let is = term.and_then(|_| fields.pop());
            let indices = fields.split_off(fields.len() - indices);
            Case {
                under: step.place,
                fields,
                indices,
                is,
                body,
            }
        };
        let each = each.into_iter().map(case).collect();
        self.pf(
            Pf::Cases(Rc::new(Cases { on, ty, goal, each })),
            Of::Type(goal),
        )
    }

    fn le_cases(&mut self, a: N, b: N, goal: Val, [l, r]: [P; 2]) -> P {
        let (a, b, ty) = (self.term(a), self.term(b), self.a_type(goal));
        self.by(K::LeCases, &[a, b, ty, l, r], Of::Type(goal))
    }

    /// A function of a proof of the statement; `work` gives its body.
    pub fn assuming(&mut self, says: St, work: &mut dyn FnMut(&mut Self, P) -> P) -> P {
        self.under(|s, place| {
            let (h, _) = s.bind(place, Name(0), s.ty(says));
            let p = s.variable(h);
            let body = work(s, p);
            s.lam(place, &[h], body, Of::Untold)
        })
    }

    fn by_equality(&mut self, a: N, b: N, goal: Val, [yes, no]: [P; 2]) -> P {
        let ([x, y], of) = ([a, b].map(|n| self.term(n)), Of::Type(goal));
        let [less, more] = [(a, b, 0), (b, a, 1)].map(|(u, v, which)| {
            let says = self.below(u, v);
            self.assuming(says, &mut |s, p| {
                let denied = s.a_denial(which, [x, y], &[p], Of::Untold);
                s.app(no, &[denied], of)
            })
        });
        let (up, down) = (self.order(a, b), self.order(b, a));
        let first = self.assuming(up, &mut |s, p| {
            let same = s.assuming(down, &mut |s, q| {
                let e = s.by(K::BothWays, &[x, y, p, q], Of::Untold);
                s.app(yes, &[e], of)
            });
            s.le_cases(b, a, goal, [same, less])
        });
        self.le_cases(a, b, goal, [first, more])
    }

    /// By `which`, at these numbers and proofs: `a < b → a ≡ b → ⊥`; the same from `b < a`; `a < b → b < a → ⊥`.
    pub fn a_denial(&mut self, which: usize, both: [P; 2], from: &[P], of: Of) -> P {
        let (term, first) = self.of_splits.denials[which].unwrap_or_else(|| {
            let mut exs = Exs::default();
            let [a, b] = [0, 1].map(|x| exs.mk(Ex::At(x)));
            let [less, more] = [(a, b), (b, a)].map(|(a, b)| (false, exs.mk(Ex::Suc(a)), b, 1));
            let same = |k| (true, a, b, k);
            let facts = [[less, same(-1)], [more, same(1)], [less, more]][which];
            let it = added_up(self.tc, &mut self.kit, &exs, &facts);
            (it.term, it.atoms[0] as usize)
        });
        self.of_splits.denials[which] = Some((term, first));
        let f = self.pf(Pf::Tm(term), Of::Untold);
        self.app(f, &[&[both[first], both[1 - first]], from].concat(), of)
    }
}
