// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Cofibrations. Nothing is ever assumed: a hypothesis is split into clauses, and the solution of each is substituted
//! into what is in hand. So a cofibration holds exactly when it is `TOP`.

use crate::globals::{ItemId, SymId};
use crate::hash::{Map, Set};
use crate::held::Held;
use crate::limit::{Limit, limit};
use crate::machine::Machine;
use crate::reads::Read;
use crate::value::*;

/// Dimensions for dimension variables, ⊤ for cofibration variables, and more symbols that hold.
/// The object is [symbols, (variable, image)…], in the order of the variables.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Subst {
    pub(crate) word: Val,
    /// the flags of the values that it may change
    pub(crate) dom: u64,
}

impl Subst {
    pub const ID: Subst = Subst {
        word: Val::NONE,
        dom: 0,
    };
}

/// How many atoms the clauses under way may hold; a quarter of it, how many clauses there may be.
const MOST: usize = 1 << 22;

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
        match self.map.binary_search_by_key(&x, |e| e.0) {
            Ok(at) => assert!(self.map[at].1 == to),
            Err(at) => self.map.insert(at, (x, to)),
        }
    }

    fn dim(&self, r: Val) -> Val {
        let image = r.atom().and_then(|x| self.image(x)).unwrap_or(r);
        assert!(image.tag() == Tag::Dim);
        image
    }

    /// False if the clause has become inconsistent.
    fn equate(&mut self, r: Val, s: Val) -> bool {
        let (r, s) = (self.dim(r), self.dim(s));
        let (to, from) = if r.payload() < s.payload() {
            (r, s)
        } else {
            (s, r)
        };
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
    fn cof_view(&self, c: Val) -> Cof {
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
            _ if r.payload() < s.payload() => self.mk(Kind::CofEq, 0, [r, s]),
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

    pub fn cof_any(&mut self, cofs: impl IntoIterator<Item = Val>) -> Val {
        let all = cofs.into_iter().enumerate();
        all.fold(Val::BOT, |a, (k, b)| {
            self.meter.tick((k >= 16).into());
            self.cof_or(a, b)
        })
    }

    pub(crate) fn substitution(&mut self, map: &mut [(Atom, Val)], held: Held) -> Subst {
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

    pub(crate) fn subst_of(&self, word: Val) -> Subst {
        match word {
            Val::NONE => Subst::ID,
            _ => Subst {
                word,
                dom: u64::from(self.aux(word)) << 6,
            },
        }
    }

    pub(crate) fn entries(&self, s: Subst) -> impl DoubleEndedIterator<Item = (Atom, Val)> + 'h {
        let run = if s == Subst::ID {
            Run::EMPTY
        } else {
            self.parts(s.word).from(1)
        };
        (0..run.len() / 2).map(move |k| ((run.get(2 * k).0 >> 1) as Atom, run.get(2 * k + 1)))
    }

    pub(crate) fn held_by(&self, s: Subst) -> Held {
        match s.dom & SYM {
            0 => Held::NONE,
            _ => Held((self.part(s.word, 0).0 >> 1) as u32),
        }
    }

    /// A dimension, or a cofibration whose parts have nothing more to substitute into.
    pub(crate) fn subst_atom(&mut self, v: Val, s: Subst) -> Val {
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
        let image = at.map_or(v, |at| Val(pairs[at][1].get()));
        assert!(image.tag() == v.tag(), "one number, one class");
        image
    }

    fn true_in(&mut self, c: Val, clause: &Clause, known: &mut Map<Val, bool>) -> bool {
        self.meter.probe();
        self.tick();
        match self.cof_view(c) {
            Cof::Known(it) => it,
            Cof::Var(x) => clause.image(x).is_some(),
            Cof::Sym(p) => {
                self.meter.tick(clause.symbols.len() as u64 / 16);
                clause.symbols.iter().any(|&q| self.g.entails(q, p))
            }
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

    /// The solutions of `clause` ∧ ⋀ `work`. A disjunction that holds already is not split. `held`: what the
    /// choices before this one hold.
    fn split(&mut self, mut work: Vec<Val>, mut clause: Clause, held: usize, out: &mut Vec<Subst>) {
        self.meter.probe();
        let held = held + work.len() + clause.map.len() + clause.symbols.len() + clause.seen.len();
        if held > MOST || out.len() > MOST / 4 {
            limit(Limit::Rows)
        }
        let mut choices = Vec::new();
        while let Some(c) = work.pop() {
            // (with no variable sent to a variable the map is searched by halves and only moved)
            let by = if clause.linked { 1 } else { 64 };
            self.meter.tick(1 + clause.map.len() as u64 / by);
            match self.cof_view(c) {
                Cof::Known(true) => {}
                Cof::Eq(r, s) if clause.equate(r, s) => {}
                Cof::Known(false) | Cof::Eq(..) => return,
                _ if !clause.seen.insert(c) => {}
                Cof::Var(x) => clause.send(x, Val::TOP),
                Cof::Sym(p) => {
                    self.reads.note(Read::Bound, p.0);
                    clause.symbols.push(p);
                }
                Cof::And(a, b) => work.extend([b, a]),
                Cof::Or(..) => choices.push(c),
            }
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
                        self.split([&choices[..], &[d]].concat(), chosen, held, out);
                    }
                }
            }
            return;
        }
        self.meter.tick(64 * clause.symbols.len() as u64);
        let held = (self.g).assume_all(&mut self.terms.build(&mut self.pen), clause.symbols);
        out.push(self.substitution(&mut clause.map, held));
    }

    /// The most general solutions of the consistent clauses: a judgment holds under `c` when it holds under each.
    pub fn clauses(&mut self, c: Val) -> impl ExactSizeIterator<Item = Subst> + use<'h> {
        let known = self.conv.clauses.get(c, c).unwrap_or_else(|| {
            let (mut all, mut met) = (Vec::new(), Set::default());
            self.split(vec![c], Clause::default(), 0, &mut all);
            all.retain(|&s| met.insert((Vec::from_iter(self.entries(s)), self.held_by(s))));
            let all = self.mk_tuple(all.iter().flat_map(|s| [s.word, Val::nat(s.dom)]));
            self.conv.clauses.put(c, c, all);
            all
        });
        let all = self.parts(known);
        self.meter.many(all.len() / 2);
        (0..all.len() / 2).map(move |k| Subst {
            word: all.get(2 * k),
            dom: all.get(2 * k + 1).0 >> 1,
        })
    }

    /// The conjunction that a solution solves.
    pub(crate) fn clause(&mut self, s: Subst) -> Val {
        let mut all = Val::TOP;
        for (y, to) in self.entries(s) {
            let atom = match to {
                Val::TOP => Val::imm(Imm::CofVar, y),
                _ => self.cof_eq(Val::dim(y), to),
            };
            all = self.cof_and(all, atom);
        }
        // (in an order that does not turn on when they were declared)
        let mut symbols = Vec::from_iter(self.g.greatest(self.held_by(s)));
        self.meter.many(symbols.len());
        if symbols.len() > 1 {
            (symbols.iter()).for_each(|p| self.reads.note(Read::Rank, p.0));
        }
        symbols.sort_by_key(|&p| (self.g.symbol(p).rank, self.g.outer(ItemId(p.0))));
        (symbols.into_iter()).fold(all, |all, p| self.cof_and(all, Val::imm(Imm::Symbol, p.0)))
    }

    pub fn entails(&mut self, a: Val, b: Val) -> bool {
        a == b || self.clauses(a).all(|s| self.holds_under(b, s))
    }

    /// Whether `s` makes the cofibration ⊤. It is read as a tree, with nothing made; the first long reading, and all
    /// after one that took four times as many formers as there are, go by substitution, which remembers shared parts.
    pub(crate) fn holds_under(&mut self, c: Val, s: Subst) -> bool {
        let known = self.conv.clauses.get(c, Val::STAR);
        let mut left = known.map_or(256, |most| (most.0 >> 1) as u32);
        if let Some(holds) = self.read_under(c, s, &mut left) {
            return holds;
        }
        let most = if known.is_none() {
            4 * self.formers(c)
        } else {
            0
        };
        self.conv.clauses.put(c, Val::STAR, Val::nat(most));
        self.subst(c, s) == Val::TOP
    }

    fn formers(&mut self, c: Val) -> u64 {
        let (mut seen, mut work) = (Set::default(), vec![c]);
        while let Some(c) = work.pop() {
            self.tick();
            if let Cof::And(a, b) | Cof::Or(a, b) = self.cof_view(c)
                && seen.insert(c)
            {
                work.extend([a, b]);
            }
        }
        (seen.len() as u64).min(1 << 29)
    }

    fn read_under(&mut self, mut c: Val, s: Subst, left: &mut u32) -> Option<bool> {
        self.meter.probe();
        loop {
            self.tick();
            let (a, b) = match self.cof_view(c) {
                Cof::Eq(r, to) => return Some(self.subst_atom(r, s) == self.subst_atom(to, s)),
                Cof::And(a, b) | Cof::Or(a, b) => (a, b),
                _ => return Some(self.subst_atom(c, s) == Val::TOP),
            };
            *left = left.checked_sub(1)?;
            let kind = self.kind(c);
            let (near, far) = if self.kind_of(a) == Some(kind) {
                (b, a)
            } else {
                (a, b)
            };
            if self.read_under(near, s, left)? == (kind == Kind::CofOr) {
                return Some(kind == Kind::CofOr);
            }
            c = far;
        }
    }

    pub fn equivalent(&mut self, a: Val, b: Val) -> bool {
        self.entails(a, b) && self.entails(b, a)
    }

    /// ∀x.φ: the clauses in which x does not occur (theory-universe.md, 16.2).
    pub(crate) fn for_all(&mut self, x: Atom, c: Val) -> Val {
        let mut any = Val::BOT;
        for (k, s) in self.clauses(c).enumerate() {
            let atoms = self.entries(s).count();
            self.meter.many(if k < 16 { atoms } else { 16 + atoms });
            if self.entries(s).all(|(y, to)| y != x && to != Val::dim(x)) {
                let clause = self.clause(s);
                any = self.cof_or(any, clause);
            }
        }
        any
    }
}
