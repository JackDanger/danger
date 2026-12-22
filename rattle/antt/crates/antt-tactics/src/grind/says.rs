// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Types as statements. What a type says does not depend on the case, so the table lasts for the search.
//! A type is read when it is first asked what it says.

use super::terms::Brought;
use super::terms::N;
use super::told::Count;
use super::told::OrBroken;
use super::trail::kept;
use super::{Search, Stop, Try};
use antt_values::cube::FIELDS;
use antt_values::value::atom_bit;
use antt_values::{Lenv, Levels, Map, Name, Scope, Tag, Val, View};
use std::rc::Rc;

/// How deep a statement is taken apart, how many parts it may have, and how many types are judged.
const DEEP: u32 = 64;
const PARTS: u32 = 2_000;
const TYPES: u64 = 100_000;
/// How deep records that hold nothing may nest.
const HOLLOW: u32 = 4;
/// The steps in which to see that a line of types is constant.
const A_LOOK: u64 = 2_000;

/// A type, numbered in the order in which it was met.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct St(pub u32);

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Says {
    Le(N, N),
    /// at any type
    Eq(N, N),
    /// a data type with no constructor, index or path
    Empty,
    /// a record whose fields are public and name no earlier field: [`Search::parts`]
    Each,
    /// any other record
    Record,
    /// data with no index or path that is a statement: [`Search::sides`]
    Sum,
    /// a function whose result type does not name its argument
    Implies(St, St),
    /// one whose result type does
    ForAll,
    /// it is known only as a whole: a stuck type, data with indices or paths, a path over a line that moves
    Opaque,
    /// other data, a universe
    Data,
    /// a function of a dimension, a cofibration or a face, and other forms of the cube
    Cube,
}

#[derive(Clone, Copy)]
pub struct Statement {
    /// the type in head form
    pub head: Val,
    pub says: Says,
}

/// A named record that packages laws.
#[derive(Clone, Copy, PartialEq)]
pub enum Predicate {
    /// each field is written as a function type
    OfFunctions,
    /// its fields name no other and are statements, with a function somewhere inside
    OfStatements,
}

#[derive(Default)]
pub struct Statements {
    all: Vec<(Val, Option<(Val, Says)>)>,
    /// what brought each, with which its terms are marked however late they are read
    brought: Vec<Brought>,
    by_value: Map<Val, St>,
    /// for orders, equations and denials: the first type that says so
    by_sides: Map<Says, St>,
    parts: Map<St, Rc<[St]>>,
    sides: Map<St, Rc<[Option<Rc<[St]>>]>>,
    terms: Map<St, N>,
    judged: Map<Val, bool>,
    pub convert: Map<(St, St, bool), Option<bool>>,
    predicates: Map<u32, Option<Predicate>>,
}

impl Statements {
    pub fn bytes(&self) -> usize {
        self.all.len() * 120 + (self.judged.len() + self.convert.len()) * 24
    }
}

impl Search<'_, '_, '_> {
    /// The number of a type of the context in hand, or over a lemma's variables.
    pub fn stated(&mut self, ty: Val) -> St {
        let all = &mut self.statements;
        *all.by_value.entry(ty).or_insert_with(|| {
            all.all.push((ty, None));
            all.brought.push(self.terms.brought);
            St(all.all.len() as u32 - 1)
        })
    }

    /// Marks what `work` reads as the statement is marked.
    pub fn as_brought<T>(&mut self, it: St, work: impl FnOnce(&mut Self) -> T) -> T {
        let its = self.statements.brought[it.0 as usize];
        let outer = std::mem::replace(&mut self.terms.brought, its);
        let done = work(self);
        self.terms.brought = outer;
        done
    }

    /// The type as it was met.
    pub fn ty(&self, it: St) -> Val {
        self.statements.all[it.0 as usize].0
    }

    pub fn statement(&mut self, it: St) -> Statement {
        let (ty, known) = self.statements.all[it.0 as usize];
        let (head, says) = known.unwrap_or_else(|| {
            let head = self.force(ty);
            let says = self.as_brought(it, |s| s.said_by(head));
            self.statements.all[it.0 as usize].1 = Some((head, says));
            (head, says)
        });
        Statement { head, says }
    }

    /// The head form of the type.
    pub fn former(&mut self, it: St) -> Val {
        self.statement(it).head
    }

    pub fn says(&mut self, it: St) -> Says {
        self.statement(it).says
    }

    /// One number for all orders between the same two terms, and one for all equations.
    pub fn first_to_say(&mut self, it: St) -> St {
        let says = self.says(it);
        let (Says::Le(a, b) | Says::Eq(a, b)) = says else {
            return it;
        };
        kept!(self.statements.by_sides, says, {
            // (it may be spelled with a variable that it drops, and that another case does not have)
            match says {
                _ if self.names_what_they_name(self.ty(it), [a, b]) => it,
                Says::Le(..) => self.order(a, b),
                _ if self.type_of(a) == Val::NONE => it,
                _ => self.equation(a, b),
            }
        })
    }

    fn said_by(&mut self, head: Val) -> Says {
        self.toil(4);
        match self.view(head) {
            View::Data(d, _, _, args) if d == self.kit.le.0 => {
                let [a, b] = [0, 1].map(|k| self.read(args.get(k), self.kit.numbers));
                Says::Le(a, b)
            }
            View::Data(d, ..) => {
                let data = self.tc.m.data(d);
                match (data.info().plain, data.cons.is_empty()) {
                    (false, _) => Says::Opaque,
                    (true, true) => Says::Empty,
                    _ if self.states(head, 0) => Says::Sum,
                    _ => Says::Data,
                }
            }
            View::Ext(..) => match self.path_of(head) {
                Some([ty, a, b]) => Says::Eq(self.read(a, ty), self.read(b, ty)),
                None if self.tc.ends(head).is_some() => Says::Opaque,
                None => Says::Cube,
            },
            View::Record(..) | View::RecTy(..) => {
                let fields = self.tc.m.tele(head, FIELDS);
                let apart = |(k, &t)| {
                    !self.tc.m.terms.mentions(t, 0, k as u32) && !self.tc.m.terms.rooted(t)
                };
                match fields.iter().enumerate().all(apart) && !self.has_a_private_field(head) {
                    true => Says::Each,
                    false => Says::Record,
                }
            }
            View::Pi(..) => match self.tc.term_pi(head) {
                None => Says::Cube,
                Some((dom, _)) if self.tc.mentions_its_variable(head) => {
                    let end = self.end_that_drops_it(head, dom);
                    end.map_or(Says::ForAll, |end| {
                        Says::Implies(self.stated(dom), self.stated(end))
                    })
                }
                Some((dom, _)) => {
                    let end = self.tc.m.pi_cod(head, Val::STAR);
                    Says::Implies(self.stated(dom), self.stated(end))
                }
            },
            View::Type(_) => Says::Data,
            _ if head.neutral() => Says::Opaque,
            _ => Says::Cube,
        }
    }

    /// For `grind_qf`: the end of a function type, if it is a call that drops the argument.
    fn end_that_drops_it(&mut self, pi: Val, dom: Val) -> Option<Val> {
        let View::Pi(_, end) = self.view(pi) else {
            return None;
        };
        (self.ground && self.tc.m.terms.def(self.tc.m.terms.head_of(end)).is_some())
            .then_some(())?;
        let (level, x) = self.tc.rigid(dom);
        let end = self.tc.m.pi_cod(pi, x);
        let end = (self.tc.a_look(A_LOOK, |tc| tc.m.force(end))).or_broken(&self.broken)?;
        (self.tc.m.reach(end, &mut Default::default()) <= level).then_some(end)
    }

    /// For a path type over a constant line, in head form: the type, and the ends.
    pub fn path_of(&mut self, head: Val) -> Option<[Val; 3]> {
        let View::Ext(1, family, _) = self.view(head) else {
            return None;
        };
        let (a, b, ty) = self.tc.ends(head)?;
        let (m, depth) = (&mut *self.tc.m, self.cx.depth as usize);
        if m.terms.mentions(family, 0, 1) || m.terms.rooted(family) {
            let i = m.fresh(head.flags());
            let at = m.raw([Val::dim(i)]);
            let line = m.family(head, at);
            let line = m.open(line);
            if line.flags() & atom_bit(i) != 0 {
                let same = self.tc.a_look(A_LOOK, |tc| tc.m.conv_ty(depth, line, ty));
                (same.or_broken(&self.broken)?).then_some(())?;
            }
        }
        Some([ty, a, b])
    }

    pub fn has_a_private_field(&mut self, head: Val) -> bool {
        let View::Record(r, ..) = self.view(head) else {
            return false;
        };
        crate::fields::private_field(self.tc, r).is_some()
    }

    /// The call's author could write field `k` of this record type.
    pub fn is_public(&self, head: Val, k: usize) -> bool {
        !matches!(self.view(head), View::Record(r, ..) if self.tc.field_hidden(r, k as u32))
    }

    /// The type as a term.
    pub fn type_term(&mut self, it: St) -> N {
        kept!(self.statements.terms, it, {
            self.as_brought(it, |s| s.read(s.ty(it), Val::NONE))
        })
    }

    /// See `states`. The count of types is lowered only by a share under a tenth, and `grind_qf` has none.
    pub fn is_a_statement(&mut self, it: St) -> Try<bool> {
        let is = match self.statements.all[it.0 as usize].1 {
            Some((_, Says::Le(..) | Says::Eq(..) | Says::Empty | Says::Sum | Says::Opaque)) => true,
            Some((_, Says::Data)) => false,
            _ => self.states(self.ty(it), 0),
        };
        match self.statements.judged.len() as u64
            > self.most(TYPES * 10).min(TYPES).max(self.most(0))
        {
            true => Err(Stop::Count(Count::Types)),
            false => Ok(is),
        }
    }

    /// The types of a telescope, each at new variables for the entries that it names.
    pub fn each_entry(&mut self, ty: Val, which: u32) -> Vec<Val> {
        let named = self.tc.m.named_later(self.tc.m.tele(ty, which));
        let (mut types, mut at) = (Vec::new(), Vec::new());
        for (k, named) in named.into_iter().enumerate() {
            types.push(self.tc.m.entry_type(ty, which, k, |_, j| at[j]));
            at.push(if named {
                self.tc.rigid(types[k]).1
            } else {
                Val::STAR
            });
        }
        types
    }

    /// The end of a function type at a new variable.
    pub fn end_at_a_variable(&mut self, pi: Val, dom: Val) -> Val {
        let x = match self.tc.mentions_its_variable(pi) {
            true => self.tc.rigid(dom).1,
            false => Val::STAR,
        };
        self.tc.m.pi_cod(pi, x)
    }

    /// A statement is a stuck type, a path, data with indices, paths or no constructor, a record with a field that is a statement, a
    /// function into one, or data with no recursion in which each constructor has such a field (for `grind_qf`: any field).
    fn states(&mut self, ty: Val, depth: u32) -> bool {
        self.descend();
        let head = self.force(ty);
        let deep = if self.may_be_put_off() {
            DEEP
        } else {
            16 * DEEP
        };
        if let Some(&known) = self.statements.judged.get(&head) {
            return known;
        } else if !self.ground && (depth > deep || self.statements.judged.len() as u64 > TYPES) {
            self.met.unread = Some(if depth > deep {
                Count::Depth
            } else {
                Count::Types
            });
            return false;
        }
        let is = match self.view(head) {
            View::Data(d, ..) => {
                let data = self.tc.m.data(d);
                let flat = |c: &antt_values::data::ConInfo| {
                    !c.recs.is_empty() && c.recs.iter().all(Option::is_none)
                };
                !data.info().plain
                    || data.sorts.len() == 1
                        && data.info().cons.iter().all(flat)
                        && (0..data.cons.len() as u32).all(|c| {
                            self.ground
                                || (self.each_entry(head, c).into_iter()).any(|it| {
                                    self.states(it, depth + 1) || self.holds_nothing(it, HOLLOW)
                                })
                        })
                    || data.cons.is_empty()
            }
            View::Record(..) | View::RecTy(..) => self.a_field_states(head, depth),
            View::Pi(..) => self.tc.term_pi(head).is_some_and(|(dom, _)| {
                let end = self.end_at_a_variable(head, dom);
                self.states(end, depth + 1) || self.ground && self.holds_nothing(end, HOLLOW)
            }),
            View::Ext(..) => self.tc.ends(head).is_some(),
            _ => head.neutral(),
        };
        self.statements.judged.insert(head, is);
        is
    }

    /// The fields that are records are looked at last, so that a chain of records is not gone through.
    fn a_field_states(&mut self, head: Val, depth: u32) -> bool {
        let named = self.tc.m.named_later(self.tc.m.tele(head, FIELDS));
        let (mut records, mut at) = (Vec::new(), Vec::new());
        for (k, named) in named.into_iter().enumerate() {
            let ty = self.tc.m.entry_type(head, FIELDS, k, |_, j| at[j]);
            let its = self.force(ty);
            if self.is_a_record(its) {
                records.push(its);
            } else if self.states(its, depth + 1) {
                return true;
            }
            at.push(if named {
                self.tc.rigid(ty).1
            } else {
                Val::STAR
            });
        }
        records.into_iter().any(|it| self.states(it, depth + 1))
    }

    /// A record with no field, or with fields of such records only.
    pub fn holds_nothing(&mut self, ty: Val, deep: u32) -> bool {
        self.descend();
        let head = self.force(ty);
        deep > 0
            && self.is_a_record(head)
            && (self.each_entry(head, FIELDS).into_iter())
                .all(|it| self.holds_nothing(it, deep - 1))
    }

    /// The types of the fields of `Each`.
    pub fn parts(&mut self, it: St) -> Rc<[St]> {
        kept!(self.statements.parts, it, {
            let head = self.former(it);
            let all = self.each_entry(head, FIELDS);
            self.as_brought(it, |s| {
                Rc::from_iter(all.into_iter().map(|ty| s.stated(ty)))
            })
        })
    }

    /// The labels of a record type's fields.
    pub fn labels(&mut self, it: St) -> Vec<Name> {
        let head = self.former(it);
        self.tc.m.terms.labels(self.tc.m.labels(head)).to_vec()
    }

    /// For each constructor of `Sum`, the types of its fields, if none names another.
    pub fn sides(&mut self, it: St) -> Rc<[Option<Rc<[St]>>]> {
        kept!(self.statements.sides, it, {
            let head = self.former(it);
            let View::Data(d, ..) = self.view(head) else {
                unreachable!("a sum")
            };
            let cons = &self.tc.m.data(d).info().cons;
            let side = |(c, info): (u32, &antt_values::data::ConInfo)| {
                (!info.dependent.contains(&true)).then_some(())?;
                let all = self.each_entry(head, c);
                let each = |s: &mut Self| Rc::from_iter(all.into_iter().map(|ty| s.stated(ty)));
                Some(self.as_brought(it, each))
            };
            Rc::from_iter((0..).zip(cons).map(side))
        })
    }

    /// The statements inside a record, a sum or an implication. Equal ones in a row count once.
    pub fn inner(&mut self, it: St) -> Vec<St> {
        let mut all = match self.says(it) {
            Says::Each => self.parts(it).to_vec(),
            Says::Sum => Vec::from_iter(self.sides(it).iter().flatten().flat_map(|it| it.to_vec())),
            Says::Implies(premise, end) => vec![premise, end],
            _ => Vec::new(),
        };
        all.dedup();
        self.toil(all.len() as u64 / 2);
        all
    }

    /// Whether the type is a named record that packages laws. A record is judged where it is first met.
    pub fn predicate(&mut self, it: St) -> Option<Predicate> {
        let Statement { head, says, .. } = self.statement(it);
        let View::Record(r, ..) = self.view(head) else {
            return None;
        };
        kept!(self.statements.predicates, r.0, {
            let fields = &self.tc.m.record(r).fields;
            let written = |&t| matches!(self.tc.m.node(t), antt_values::Node::Pi(..));
            if !fields.is_empty() && fields.iter().all(written) && self.states(head, 0) {
                Some(Predicate::OfFunctions)
            } else {
                let laws = says == Says::Each
                    && self
                        .parts(it)
                        .iter()
                        .all(|&part| self.states(self.ty(part), 1));
                (laws && self.holds_a_function(it)).then_some(Predicate::OfStatements)
            }
        })
    }

    fn holds_a_function(&mut self, it: St) -> bool {
        let (mut todo, mut left) = (vec![self.ty(it)], DEEP);
        while let Some(ty) = todo.pop().filter(|_| left > 0) {
            left -= 1;
            let head = self.force(ty);
            match self.view(head) {
                View::Pi(..) => return true,
                View::Record(..) | View::RecTy(..) => todo.extend(self.each_entry(head, FIELDS)),
                _ => {}
            }
        }
        false
    }

    fn made(&mut self, says: Says, ty: impl FnOnce(&mut Self) -> Val) -> St {
        kept!(self.statements.by_sides, says, {
            let ty = ty(self);
            let it = self.stated(ty);
            self.statements.all[it.0 as usize].1 = Some((ty, says));
            it
        })
    }

    /// `a ≤ b`.
    pub fn order(&mut self, a: N, b: N) -> St {
        self.made(Says::Le(a, b), |s| {
            let sides = [a, b].map(|n| s.shown(n));
            let lv = Lenv::new(Levels::NONE, s.cx.held());
            s.tc.m.data_value(s.kit.le.0, 0, lv, &sides)
        })
    }

    /// `a ≡ b`, at their type.
    pub fn equation(&mut self, a: N, b: N) -> St {
        self.made(Says::Eq(a, b), |s| {
            let parts = [s.type_of(a), s.shown(a), s.shown(b)];
            let [family, from, to] = [3, 1, 0].map(|x| s.tc.m.out().var(x));
            let text = s.tc.path_type(family, from, to);
            s.tc.m.eval_with(Scope::empty(Lenv::NONE), &parts, text)
        })
    }

    /// `it → ⊥`.
    pub fn denial(&mut self, it: St) -> St {
        let bottom = self.stated(self.kit.absurd);
        self.made(Says::Implies(it, bottom), |s| {
            let x = s.tc.m.out().var(0);
            let text = s.tc.m.out().pi(Name(0), x, s.kit.bottom.1);
            (s.tc.m).eval_with(Scope::empty(Lenv::NONE), &[s.ty(it)], text)
        })
    }

    pub fn is_bottom(&mut self, it: St) -> bool {
        let head = self.force(self.ty(it));
        head.tag() == Tag::Data && self.tc.m.aux(head) == self.kit.bottom.0.0
    }

    /// Brings into sight the terms that the statement names.
    pub fn see_statement(&mut self, it: St) {
        let (mut todo, mut left) = (vec![(it, 0)], PARTS);
        while let Some((it, depth)) = todo.pop().filter(|_| left > 0) {
            left -= 1;
            self.toil(1);
            let inner = self.inner(it);
            match self.says(it) {
                Says::Le(a, b) | Says::Eq(a, b) => {
                    self.see(a);
                    self.see(b);
                }
                Says::Opaque => {
                    let n = self.type_term(it);
                    self.see(n);
                }
                _ => {}
            }
            self.see_the_name(it);
            if !self.is_far_inside(depth + 1) {
                todo.extend(inner.into_iter().rev().map(|it| (it, depth + 1)));
            }
        }
    }

    /// A declared record at arguments is a call that a key may fit.
    pub fn see_the_name(&mut self, it: St) {
        let head = self.former(it);
        if matches!(self.view(head), View::Record(.., args) if !args.is_empty()) && !self.ground {
            let n = self.type_term(it);
            self.see(n);
        }
    }
}
