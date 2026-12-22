// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Cofibrations. Nothing is ever assumed: a hypothesis is split into clauses, and the solution of each is substituted
//! into what is in hand. So a cofibration holds exactly when it is `TOP`.

use crate::globals::SymId;
use crate::hash::{Map, Set};
use crate::held::Held;
use crate::limit::{Limit, limit};
use crate::machine::Machine;
use crate::term::{Node, Tm};
use crate::value::*;

/// Dimensions for dimension variables, ⊤ for cofibration variables, and more symbols that hold.
/// The object is [symbols, (variable, image)…], in the order of the variables.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Subst {
    pub word: Val,
    /// the flags of the values that it may change
    pub dom: u64,
}

impl Subst {
    pub const ID: Subst = Subst {
        word: Val::NONE,
        dom: 0,
    };
}

/// How many atoms the clauses under way may hold; a quarter of it, how many clauses there may be.
const MOST: usize = 1 << 22;

/// The aux of a `Put` that keeps how a cofibration was written.
pub(crate) const WRITTEN: u32 = u32::MAX - 1;

enum Cof {
    Known(bool),
    Var(Atom),
    Sym(SymId),
    Eq(Val, Val),
    And(Val, Val),
    Or(Val, Val),
}

/// A conjunction of atoms, solved: each class of dimensions goes to its endpoint or to its least variable.
#[derive(Clone, Default)]
struct Clause {
    /// in the order of the variables
    map: Vec<(Atom, Val)>,
    /// some variable goes to a variable
    linked: bool,
    symbols: Vec<SymId>,
    seen: Set<Val>,
}

impl Clause {
    fn image(&self, x: Atom) -> Option<Val> {
        let at = self.map.binary_search_by_key(&x, |e| e.0);
        at.ok().map(|at| self.map[at].1)
    }

    fn send(&mut self, x: Atom, to: Val) {
        if let Err(at) = self.map.binary_search_by_key(&x, |e| e.0) {
            self.map.insert(at, (x, to));
        }
    }

    fn dim(&self, r: Val) -> Val {
        r.atom().and_then(|x| self.image(x)).unwrap_or(r)
    }

    /// False if the clause has become inconsistent.
    fn equate(&mut self, m: &Machine, r: Val, s: Val) -> bool {
        let (r, s) = (self.dim(r), self.dim(s));
        let (to, from) = if m.comes_first(r, s) { (r, s) } else { (s, r) };
        let Some(x) = from.atom().filter(|_| r != s) else {
            return r == s;
        };
        if self.linked {
            let class = self.map.iter_mut().filter(|e| e.1 == from);
            class.for_each(|e| e.1 = to);
        }
        self.linked |= to.atom().is_some();
        self.send(x, to);
        true
    }
}

impl<'h> Machine<'h> {
    fn cof_view(&self, mut c: Val) -> Cof {
        while c.tag() == Tag::Cell && self.cell(c) != Val::NONE {
            c = self.cell(c);
        }
        match c.as_imm() {
            Some((Imm::CofVar, x)) => Cof::Var(x),
            Some((Imm::Symbol, p)) => Cof::Sym(SymId(p)),
            Some((Imm::Top | Imm::Bot, _)) => Cof::Known(c == Val::TOP),
            _ => match (self.kind(c), self.part(c, 0), self.part(c, 1)) {
                (Kind::CofEq, r, s) => Cof::Eq(r, s),
                (Kind::CofAnd, a, b) => Cof::And(a, b),
                (Kind::CofOr, a, b) => Cof::Or(a, b),
                _ => unreachable!("a cofibration"),
            },
        }
    }

    pub fn is_cof(&self, v: Val) -> bool {
        match v.as_imm() {
            Some((imm, _)) => matches!(imm, Imm::Top | Imm::Bot | Imm::CofVar | Imm::Symbol),
            None => matches!(
                self.kind_of(v),
                Some(Kind::CofEq | Kind::CofAnd | Kind::CofOr)
            ),
        }
    }

    pub fn cof_eq(&mut self, r: Val, s: Val) -> Val {
        match (r.atom(), s.atom()) {
            _ if r == s => Val::TOP,
            (None, None) => Val::BOT,
            _ if self.comes_first(r, s) => self.mk(Kind::CofEq, 0, [r, s]),
            _ => self.mk(Kind::CofEq, 0, [s, r]),
        }
    }

    pub fn cof_and(&mut self, a: Val, b: Val) -> Val {
        match (a, b) {
            (Val::BOT, _) | (_, Val::TOP) => a,
            (_, Val::BOT) | (Val::TOP, _) => b,
            _ if a == b => a,
            _ => self.mk(Kind::CofAnd, 0, [a, b]),
        }
    }

    pub fn cof_or(&mut self, a: Val, b: Val) -> Val {
        match (a, b) {
            (Val::TOP, _) | (_, Val::BOT) => a,
            (_, Val::TOP) | (Val::BOT, _) => b,
            _ if a == b => a,
            _ => self.mk(Kind::CofOr, 0, [a, b]),
        }
    }

    /// A cell for a cofibration, [what it comes to, form, parts…], that keeps how it was written. Forms: 0 =, 1 ∧, 2 ∨,
    /// 3 an atom that holds, as a number.
    pub(crate) fn written_cof(&mut self, parts: [Val; 4]) -> Val {
        let cell = self.mk(Kind::Put, WRITTEN, parts);
        self.set_cell(cell, parts[0]);
        cell
    }

    /// Its form and parts.
    pub fn as_written(&self, v: Val) -> Option<(u64, [Val; 2])> {
        let is = v.tag() == Tag::Cell && self.aux(v) == WRITTEN && self.kind(v) == Kind::Put;
        is.then(|| match self.part(v, 1).0 >> 1 {
            3 => (3, [Val(self.part(v, 2).0 >> 1); 2]),
            form => (form, [self.part(v, 2), self.part(v, 3)]),
        })
    }

    pub(crate) fn holds_as(&mut self, atom: Val) -> Val {
        self.written_cof([Val::TOP, Val::nat(3), Val::nat(atom.0), Val::NONE])
    }

    pub(crate) fn cof_as_written(&mut self, env: Env, t: Tm) -> Val {
        let whole = self.atomic(env, t);
        let (form, a, b) = match self.terms.node(t) {
            Node::Eq(a, b) => (0, self.atomic(env, a), self.atomic(env, b)),
            Node::And(a, b) => (1, self.later(env, a), self.later(env, b)),
            Node::Or(a, b) => (2, self.later(env, a), self.later(env, b)),
            Node::Sym(p) if whole == Val::TOP => return self.holds_as(Val::imm(Imm::Symbol, p.0)),
            _ => return whole,
        };
        self.so_written(whole, form, a, b)
    }

    /// `r = s`, written so.
    pub fn equation(&mut self, r: Val, s: Val) -> Val {
        let whole = self.cof_eq(r, s);
        self.so_written(whole, 0, r, s)
    }

    /// By ∧ (1) or ∨ (2), written so.
    pub fn connected(&mut self, form: u64, a: Val, b: Val) -> Val {
        let [x, y] = [a, b].map(|it| self.force(it));
        let whole = if form == 1 {
            self.cof_and(x, y)
        } else {
            self.cof_or(x, y)
        };
        self.so_written(whole, form, a, b)
    }

    fn so_written(&mut self, whole: Val, form: u64, a: Val, b: Val) -> Val {
        match (form, a, b) {
            (1, Val::TOP, it) | (1, it, Val::TOP) | (2, Val::BOT, it) | (2, it, Val::BOT) => it,
            (1.., Val::TOP | Val::BOT, _) | (1.., _, Val::TOP | Val::BOT) => whole,
            _ => self.written_cof([whole, Val::nat(form), a, b]),
        }
    }

    pub fn cof_any(&mut self, cofs: impl IntoIterator<Item = Val>) -> Val {
        cofs.into_iter().fold(Val::BOT, |a, b| self.cof_or(a, b))
    }

    pub fn substitution(&mut self, map: &mut [(Atom, Val)], held: Held) -> Subst {
        map.sort_unstable_by_key(|e| e.0);
        let map = map.iter().filter(|&&(x, to)| to != Val::dim(x));
        let sym = if held == Held::NONE { 0 } else { SYM };
        let dom = map.clone().fold(sym, |dom, e| dom | atom_bit(e.0));
        if dom == 0 {
            return Subst::ID;
        }
        let pairs = map.flat_map(|&(x, to)| [Val::nat(x.into()), to]);
        let parts = [Val::nat(held.0.into())].into_iter().chain(pairs);
        let word = self.mk(Kind::Subst, (dom >> 6) as u32, parts);
        Subst { word, dom }
    }

    pub fn subst_of(&self, word: Val) -> Subst {
        match word {
            Val::NONE => Subst::ID,
            _ => Subst {
                word,
                dom: u64::from(self.aux(word)) << 6,
            },
        }
    }

    pub fn entries(&self, s: Subst) -> impl DoubleEndedIterator<Item = (Atom, Val)> + 'h {
        let run = if s == Subst::ID {
            Run::EMPTY
        } else {
            self.parts(s.word).from(1)
        };
        (0..run.len() / 2).map(move |k| ((run.get(2 * k).0 >> 1) as Atom, run.get(2 * k + 1)))
    }

    pub fn held_by(&self, s: Subst) -> Held {
        match s.dom & SYM {
            0 => Held::NONE,
            _ => Held((self.part(s.word, 0).0 >> 1) as u32),
        }
    }

    /// A dimension, or a cofibration whose parts have nothing more to substitute into.
    pub fn subst_atom(&mut self, v: Val, s: Subst) -> Val {
        let x = match v.as_imm() {
            _ if s == Subst::ID => return v,
            Some((Imm::Symbol, p)) if self.symbol_holds(self.held_by(s), SymId(p)) => {
                return Val::TOP;
            }
            Some((Imm::CofVar, x)) => Some(x),
            Some(_) => None,
            None => v.atom(),
        };
        let pairs = self.parts(s.word).0[1..].as_chunks::<2>().0;
        let key = |x: Atom| Val::nat(x.into()).0;
        let at = x.and_then(|x| pairs.binary_search_by_key(&key(x), |e| e[0].get()).ok());
        let to = at.map_or(v, |at| Val(pairs[at][1].get()));
        assert!(to.tag() == v.tag() || v.tag() != Tag::Dim && to.tag() != Tag::Dim);
        to
    }

    fn true_in(&mut self, c: Val, clause: &Clause, known: &mut Map<Val, bool>) -> bool {
        self.meter.probe();
        self.tick();
        match self.cof_view(c) {
            Cof::Known(it) => it,
            Cof::Var(x) => clause.image(x).is_some(),
            Cof::Sym(p) => clause.symbols.iter().any(|&q| self.symbol_entails(q, p)),
            Cof::Eq(r, s) => clause.dim(r) == clause.dim(s),
            _ if known.contains_key(&c) => known[&c],
            Cof::And(a, b) | Cof::Or(a, b) => {
                let first = self.true_in(a, clause, known);
                let decided = first == (self.kind(c) == Kind::CofOr);
                let it = if decided {
                    first
                } else {
                    self.true_in(b, clause, known)
                };
                known.insert(c, it);
                it
            }
        }
    }

    /// The solutions of `clause` ∧ ⋀ `work`. A disjunction that holds already is not split.
    /// `held`: what the choices before this one hold. False: `out` wants no more. Where all of `goal` holds no solution is wanted.
    fn split(
        &mut self,
        mut work: Vec<Val>,
        mut clause: Clause,
        held: usize,
        goal: &[Val],
        out: &mut dyn FnMut(&mut Self, Subst) -> bool,
    ) -> bool {
        self.meter.probe();
        let held = held + work.len() + clause.map.len() + clause.symbols.len() + clause.seen.len();
        if held > MOST {
            limit(Limit::Rows)
        }
        let mut choices = Vec::new();
        while let Some(c) = work.pop() {
            let by = if clause.linked { 1 } else { 64 };
            self.meter.tick(1 + clause.map.len() as u64 / by);
            match self.cof_view(c) {
                Cof::Known(true) => {}
                Cof::Eq(r, s) if clause.equate(self, r, s) => {}
                Cof::Known(false) | Cof::Eq(..) => return true,
                _ if !clause.seen.insert(c) => {}
                Cof::Var(x) => clause.send(x, Val::TOP),
                Cof::Sym(p) => {
                    self.is_assumed(p);
                    clause.symbols.push(p);
                }
                Cof::And(a, b) => work.extend([b, a]),
                Cof::Or(..) => choices.push(c),
            }
        }
        // (the first that is written is split first)
        choices.reverse();
        if !goal.is_empty() {
            if goal
                .iter()
                .all(|&y| self.true_in(y, &clause, &mut Map::default()))
            {
                return true;
            }
            let near = self.atoms_of(goal);
            choices.sort_by_cached_key(|&c| !self.atoms_of(&[c]).is_disjoint(&near));
        }
        while let Some(c) = choices.pop() {
            if self.true_in(c, &clause, &mut Map::default()) {
                continue;
            }
            let (mut open, mut met) = (vec![c], Set::default());
            while let Some(d) = open.pop() {
                match self.cof_view(d) {
                    _ if !met.insert(d) => {}
                    Cof::Or(a, b) => open.extend([b, a]),
                    _ => {
                        let mut chosen = clause.clone();
                        choices.iter().for_each(|c| _ = chosen.seen.remove(c));
                        self.meter.tick(chosen.seen.len() as u64);
                        if !self.split([&choices[..], &[d]].concat(), chosen, held, goal, out) {
                            return false;
                        }
                    }
                }
            }
            return true;
        }
        self.meter.tick(64 * clause.symbols.len() as u64);
        let held = self.held_of(clause.symbols);
        let s = self.substitution(&mut clause.map, held);
        out(self, s)
    }

    fn atoms_of(&mut self, cofs: &[Val]) -> Set<Val> {
        let (mut work, mut all) = (cofs.to_vec(), Set::default());
        while let Some(c) = work.pop() {
            self.tick();
            if all.insert(c) && c.tag() == Tag::Obj {
                work.extend(self.parts(c).iter());
            }
        }
        all.retain(|c| c.flags() != 0 && c.tag() != Tag::Obj);
        all
    }

    /// The most general solutions of the consistent clauses: a judgment holds under `c` when it holds under each.
    pub fn clauses(&mut self, c: Val) -> impl ExactSizeIterator<Item = Subst> + use<'h> {
        let known = self.conv.clauses.get(c, c).unwrap_or_else(|| {
            let (mut all, mut met) = (Vec::new(), Set::default());
            self.split(vec![c], Clause::default(), 0, &[], &mut |_, s| {
                all.push(s);
                if all.len() > MOST / 4 {
                    limit(Limit::Rows)
                }
                true
            });
            all.retain(|&s| met.insert((Vec::from_iter(self.entries(s)), self.held_by(s))));
            let all = self.mk_tuple(all.iter().flat_map(|s| [s.word, Val::nat(s.dom)]));
            self.conv.clauses.put(c, c, all);
            all
        });
        let all = self.parts(known);
        (0..all.len() / 2).map(move |k| Subst {
            word: all.get(2 * k),
            dom: all.get(2 * k + 1).0 >> 1,
        })
    }

    /// The conjunction that a solution solves.
    pub fn clause(&mut self, s: Subst) -> Val {
        let mut all = Val::TOP;
        for (y, to) in self.entries(s) {
            let atom = match to {
                Val::TOP => Val::imm(Imm::CofVar, y),
                _ => self.cof_eq(Val::dim(y), to),
            };
            all = self.cof_and(all, atom);
        }
        let symbols = self.greatest(self.held_by(s));
        symbols.fold(all, |all, p| self.cof_and(all, Val::imm(Imm::Symbol, p.0)))
    }

    /// The clause that `inner` solves entails the one that `outer` solves.
    pub fn lies_within(&mut self, inner: Subst, outer: Subst) -> bool {
        self.tick();
        self.entries(outer).all(|(x, to)| match to {
            Val::TOP => self.subst_atom(Val::cof_var(x), inner) == Val::TOP,
            _ => self.subst_atom(Val::dim(x), inner) == self.subst_atom(to, inner),
        }) && self.includes(self.held_by(inner), self.held_by(outer))
    }

    pub fn entails(&mut self, a: Val, b: Val) -> bool {
        if a == b || b == Val::TOP {
            return true;
        }
        // (what is written on both sides is not split)
        let (cases, wanted) = (self.spread(a, Kind::CofOr), self.spread(b, Kind::CofAnd));
        let ways = Vec::from_iter(wanted.iter().map(|&y| self.spread(y, Kind::CofOr)));
        cases.into_iter().rev().all(|x| {
            let given = self.spread(x, Kind::CofAnd);
            let open = |(y, ways): &(&Val, &Vec<Val>)| !given.contains(y) && !ways.contains(&x);
            let rest = Vec::from_iter(wanted.iter().zip(&ways).filter(open).map(|it| *it.0));
            let holds = |m: &mut Self, s| rest.iter().all(|&y| m.subst(y, s) == Val::TOP);
            match self.conv.clauses.get(x, x) {
                _ if rest.is_empty() => true,
                Some(_) => self.clauses(x).all(|s| holds(self, s)),
                None => self.split(vec![x], Clause::default(), 0, &rest, &mut |_, _| false),
            }
        })
    }

    /// The parts of a conjunction or disjunction; itself, if it has many.
    fn spread(&mut self, whole: Val, kind: Kind) -> Vec<Val> {
        let (mut work, mut all) = (vec![whole], Vec::new());
        for _ in 0..128 {
            match work.pop() {
                Some(it) if self.kind_of(it) == Some(kind) => work.extend(self.parts(it).iter()),
                Some(it) => all.push(it),
                None => return all,
            }
        }
        vec![whole]
    }

    pub fn equivalent(&mut self, a: Val, b: Val) -> bool {
        self.entails(a, b) && self.entails(b, a)
    }

    /// ∀x.φ: the clauses in which x does not occur (theory-universe.md, 16.2).
    pub fn for_all(&mut self, x: Atom, c: Val) -> Val {
        let mut any = Val::BOT;
        for s in self.clauses(c) {
            if self.entries(s).all(|(y, to)| y != x && to != Val::dim(x)) {
                let clause = self.clause(s);
                any = self.cof_or(any, clause);
            }
        }
        any
    }
}
