// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Proofs as they are noted: a graph that outlasts the cases, and is written as a term only once the goal is proved (write.rs).

use super::Search;
use super::sets::Sets;
use super::terms::N;
use crate::omega::kit::K;
use crate::omega::write::Ex;
use antt_values::{ConId, Labels, Map, Name, Tm, Val};
use std::rc::Rc;

/// A proof, or any other term.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct P(pub u32);

/// A variable that the search has bound.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct V(pub u32);

/// A place where variables are bound: a case, or a run of the goal's binders. An inner one has the greater number.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Under(pub u32);

/// The places whose variables a term names: the number of a set (sets.rs). 0 is the empty one.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub struct Needs(u32);

pub struct Var {
    pub level: u32,
    pub val: Val,
    pub ty: Val,
    pub name: Name,
    pub is: Bound,
    pub needs: Needs,
}

#[derive(Clone, Copy)]
pub enum Bound {
    Binder,
    /// It stands for this term, of which the search knows the type alone.
    For(P),
}

/// The type of a term, as far as it is at hand.
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Of {
    /// a path at the type of its ends
    Path(N, N),
    Type(Val),
    Untold,
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Pf {
    Term(N),
    /// a value with its type, which is `NONE` if the value tells it or is itself a type
    Val(Val, Val),
    /// a term of the context in which the search began
    Tm(Tm),
    App(P, Rc<[P]>),
    Proj(P, Name),
    Rec(Labels, Rc<[P]>),
    Con(ConId, Rc<[P]>),
    Lam(Under, Rc<[V]>, P),
    Refl(N),
    /// a path, noted with its ends
    At(P, N, N),
    Sym(P),
    Trans(Rc<[P]>),
    /// A path from the first term, which has these paths in place of its parts at these places. Each begins at its part, and the whole
    /// ends in what converts with the second term.
    Along(N, Rc<[(u32, P)]>, N),
    /// A path by its body, a term of the context of this depth, then a variable for each path, then the dimension; with the search's
    /// variables that it names.
    Line(Tm, u32, Rc<[V]>, Rc<[P]>),
    /// From a path between two values of one constructor: the path between their fields at this position.
    Field(P, u32),
    /// From a path between values of two constructors, or two numerals: ⊥.
    Apart(P),
    /// An element moved along a path of types.
    Moved(P, P),
    /// From an element of this empty type, one of that type.
    Absurd(P, Val, Val),
    Cases(Rc<Cases>),
    /// ⊥, from these facts and the refutation that numbers.rs keeps under this number
    Refuted(u32, Rc<[P]>),
    /// two numbers that are equal once both are multiplied out
    Same(Ex, Ex),
}

/// The eliminator of `ty` at `on`, into a goal that does not name it.
#[derive(PartialEq, Eq, Hash, Debug)]
pub struct Cases {
    pub on: P,
    pub ty: Val,
    pub goal: Val,
    /// one for each constructor of the sort
    pub each: Vec<Case>,
}

#[derive(PartialEq, Eq, Hash, Debug)]
pub struct Case {
    pub under: Under,
    pub fields: Vec<V>,
    /// proofs that the indices are the constructor's, if the type has any and the case knows of them
    pub indices: Vec<V>,
    /// the proof that `on` is the constructor at the fields
    pub is: Option<V>,
    pub body: P,
}

impl Pf {
    /// How many parts it lists.
    fn size(&self) -> u64 {
        let it = match self {
            Pf::App(_, all) | Pf::Rec(_, all) | Pf::Con(_, all) => all.len(),
            Pf::Trans(all) | Pf::Refuted(_, all) | Pf::Line(.., all) => all.len(),
            Pf::Lam(_, all, _) => all.len(),
            Pf::Along(_, all, _) => all.len(),
            Pf::Cases(it) => it.each.iter().map(|it| 4 + it.fields.len()).sum(),
            _ => 0,
        };
        it as u64
    }
}

pub struct Row {
    pub is: Pf,
    pub of: Of,
    pub needs: Needs,
}

#[derive(Default)]
pub struct Proofs {
    pub rows: Vec<Row>,
    known: Map<Pf, P>,
    pub vars: Vec<Var>,
    /// by level and binder
    pub var_at: Map<(u32, u32), V>,
    named: Map<P, V>,
    /// the values of rows that the text could write: its terms, their fields and their calls
    valued: Map<P, Val>,
    places: u32,
    pub sets: Sets,
    /// a depth above the levels of all variables
    pub deepest: u32,
}

impl Proofs {
    pub fn bytes(&self) -> usize {
        self.rows.len() * 200 + self.vars.len() * 100 + self.sets.bytes()
    }

    pub fn row(&self, p: P) -> &Row {
        &self.rows[p.0 as usize]
    }

    pub fn var(&self, x: V) -> &Var {
        &self.vars[x.0 as usize]
    }

    /// The innermost first.
    pub fn places(&self, it: Needs) -> impl Iterator<Item = Under> {
        self.sets.members(it.0).map(Under)
    }

    pub fn has(&self, it: Needs, place: Under) -> bool {
        self.places(it).find(|&it| it <= place) == Some(place)
    }

    pub fn names(&self, p: P, place: Under) -> bool {
        self.has(self.row(p).needs, place)
    }

    pub fn both(&mut self, a: Needs, b: Needs) -> Needs {
        Needs(self.sets.both(a.0, b.0))
    }

    fn without(&mut self, a: Needs, place: Under) -> Needs {
        Needs(self.sets.without(a.0, place.0))
    }
}

impl Search<'_, '_, '_> {
    /// Notes a proof. Equal ones share a row, and the type that was first given stands, unless the term may have several.
    pub fn pf(&mut self, mut is: Pf, of: Of) -> P {
        let size = is.size();
        while let Some(&known) = self.proofs.known.get(&is)
            && (!matches!(is, Pf::Rec(..) | Pf::Con(..)) || self.proofs.row(known).of == of)
        {
            self.toil(1 + size / 8);
            // (a path that was noted without these ends is noted again with them)
            match of {
                Of::Path(a, b) if self.proofs.row(known).of != of => is = Pf::At(known, a, b),
                _ => return known,
            }
        }
        self.toil(8 + size);
        let needs = self.needed_by(&is);
        let needs = match of {
            Of::Path(a, b) => self.with_terms(needs, &[a, b]),
            Of::Type(ty) => self.with_values(needs, &[ty]),
            Of::Untold => needs,
        };
        let it = P(self.proofs.rows.len() as u32);
        self.proofs.known.insert(is.clone(), it);
        self.proofs.rows.push(Row { is, of, needs });
        it
    }

    fn with_terms(&mut self, needs: Needs, all: &[N]) -> Needs {
        (all.iter()).fold(needs, |it, &n| {
            let more = self.needs(n);
            self.proofs.both(it, more)
        })
    }

    fn with_values(&mut self, needs: Needs, all: &[Val]) -> Needs {
        (all.iter()).fold(needs, |it, &v| {
            let more = self.needs_of(v);
            self.proofs.both(it, more)
        })
    }

    fn with_proofs(&mut self, needs: Needs, all: impl IntoIterator<Item = P>) -> Needs {
        let proofs = &mut self.proofs;
        (all.into_iter()).fold(needs, |it, p| proofs.both(it, proofs.row(p).needs))
    }

    fn needed_by(&mut self, is: &Pf) -> Needs {
        let none = Needs::default();
        let own = match is {
            Pf::Term(n) | Pf::Refl(n) => self.needs(*n),
            Pf::Val(a, b) | Pf::Absurd(_, a, b) => self.with_values(none, &[*a, *b]),
            Pf::Lam(under, vars, body) => return self.bound(*under, vars, *body),
            Pf::Along(a, _, b) => self.with_terms(none, &[*a, *b]),
            Pf::Line(_, _, named, _) => {
                let proofs = &mut self.proofs;
                (named.iter()).fold(none, |it, &x| proofs.both(it, proofs.var(x).needs))
            }
            Pf::Cases(it) => {
                let types = self.with_values(none, &[it.ty, it.goal]);
                let first = self.with_proofs(types, [it.on]);
                return it.each.iter().fold(first, |all, case| {
                    let its = self.bound(case.under, &[], case.body);
                    self.proofs.both(all, its)
                });
            }
            Pf::Same(a, b) => {
                let atoms = super::sums::atoms_of(self, &[*a, *b]);
                self.with_terms(none, &atoms)
            }
            _ => none,
        };
        self.with_proofs(own, is.rows())
    }

    /// What the body and the types of the variables name outside `under`.
    fn bound(&mut self, under: Under, vars: &[V], body: P) -> Needs {
        let proofs = &mut self.proofs;
        let first = proofs.row(body).needs;
        let all = (vars.iter()).fold(first, |it, &x| proofs.both(it, proofs.var(x).needs));
        proofs.without(all, under)
    }

    /// A new place at which to bind variables.
    pub fn a_place(&mut self) -> Under {
        self.proofs.places += 1;
        Under(self.proofs.places)
    }

    /// One more variable of the context in hand, a term of type `ty`.
    pub fn bind(&mut self, under: Under, name: Name, ty: Val) -> (V, Val) {
        let own = Needs(self.proofs.sets.over(under.0, 0));
        self.one_more(Bound::Binder, own, name, ty)
    }

    fn one_more(&mut self, is: Bound, own: Needs, name: Name, ty: Val) -> (V, Val) {
        self.toil(32);
        // (a type that was noted in another case may be spelled with a variable that it drops)
        let ty = match self.is_in_scope(ty) {
            true => ty,
            false => {
                let it = self.read(ty, Val::NONE);
                self.shown(it)
            }
        };
        let needs = self.with_values(own, &[ty]);
        let (level, x) = (self.cx.depth, V(self.proofs.vars.len() as u32));
        let (cx, val) = self.tc.m.assume_so(self.cx, ty, false);
        (self.cx, self.proofs.deepest) = (cx, self.proofs.deepest.max(cx.depth));
        (self.proofs.var_at).insert((level, self.tc.m.binder_of(val)), x);
        (self.proofs.vars).push(Var {
            level,
            val,
            ty,
            name,
            is,
            needs,
        });
        (x, val)
    }

    /// It has a value of its own, the same in all cases, and needs no variable to stand for it.
    pub fn is_written(&self, p: P) -> bool {
        matches!(self.proofs.row(p).is, Pf::Val(..) | Pf::Term(_))
            || self.proofs.valued.contains_key(&p)
    }

    /// The term as a value: itself if it is one, else a variable that stands for it from here on in this case.
    pub fn as_value(&mut self, p: P, ty: Val) -> Val {
        // (a proof from another place may name a variable that stood for a term there)
        if let Some(it) = self.value_written(p)
            && (self.proofs.named.is_empty()
                || (self.bound_in(it).into_iter()).all(|x| self.is_bound_here(x)))
        {
            return it;
        }
        self.as_unknown(p, ty)
    }

    /// A variable that stands for the term from here on in this case.
    pub fn as_unknown(&mut self, p: P, ty: Val) -> Val {
        let had = self.proofs.named.get(&p).copied();
        if let Some(x) = had.filter(|&x| self.is_bound_here(x)) {
            return self.proofs.var(x).val;
        }
        let (x, val) = self.one_more(Bound::For(p), self.proofs.row(p).needs, Name(0), ty);
        self.proofs.named.insert(p, x);
        val
    }

    pub(super) fn is_bound_here(&self, x: V) -> bool {
        let it = self.proofs.var(x);
        it.level < self.cx.depth && self.tc.m.at_level(self.cx.env, it.level) == it.val
    }

    fn value_written(&mut self, p: P) -> Option<Val> {
        self.probe();
        match self.proofs.row(p).is {
            Pf::Val(v, _) => Some(v),
            Pf::Term(n) => Some(self.shown(n)),
            _ if let Some(&known) = self.proofs.valued.get(&p) => Some(known),
            Pf::Tm(t) => {
                let it = self.tc.m.later_in(self.call.cx.env, t);
                self.proofs.valued.insert(p, it);
                Some(it)
            }
            Pf::Proj(whole, label) => {
                self.descend();
                let record = match self.proofs.row(whole).of {
                    Of::Type(of) => self.as_value(whole, of),
                    _ => self.value_written(whole)?,
                };
                let it = self.tc.m.proj(record, label);
                if self.is_written(whole) {
                    self.proofs.valued.insert(p, it);
                }
                Some(it)
            }
            Pf::App(f, ref args) => {
                let all = Vec::from_iter([f].into_iter().chain(args.iter().copied()));
                let written = |it| match self.proofs.row(it).is {
                    Pf::Val(..) | Pf::Term(_) | Pf::Tm(_) => self.value_written(it),
                    _ => self.proofs.valued.get(&it).copied(),
                };
                let all = all.into_iter().map(written).collect::<Option<Vec<_>>>()?;
                self.tc.m.open(all[0]).stuck().then_some(())?;
                let it = self.tc.m.apps(all[0], all[1..].iter().copied());
                self.proofs.valued.insert(p, it);
                Some(it)
            }
            _ => None,
        }
    }

    pub fn term(&mut self, n: N) -> P {
        self.pf(Pf::Term(n), Of::Untold)
    }

    /// A value of type `ty`.
    pub fn val(&mut self, v: Val, ty: Val) -> P {
        let of = ty.some().map_or(Of::Untold, Of::Type);
        self.pf(Pf::Val(v, ty), of)
    }

    /// A type as a term.
    pub fn a_type(&mut self, ty: Val) -> P {
        self.pf(Pf::Val(ty, Val::NONE), Of::Untold)
    }

    pub fn variable(&mut self, x: V) -> P {
        let (val, ty) = (self.proofs.var(x).val, self.proofs.var(x).ty);
        self.val(val, ty)
    }

    pub fn app(&mut self, f: P, args: &[P], of: Of) -> P {
        self.pf(Pf::App(f, args.into()), of)
    }

    /// A member of `arith`, applied.
    pub fn by(&mut self, k: K, args: &[P], of: Of) -> P {
        let f = self.kit.call(self.tc, k, &[]);
        let f = self.pf(Pf::Tm(f), Of::Untold);
        self.app(f, args, of)
    }

    pub fn refl(&mut self, n: N) -> P {
        self.pf(Pf::Refl(n), Of::Path(n, n))
    }

    /// The path from `a` to `b` with these paths in place of `a`'s parts.
    pub fn along(&mut self, a: N, paths: &[(u32, P)], b: N) -> P {
        self.pf(Pf::Along(a, paths.into(), b), Of::Path(a, b))
    }

    /// The path between two terms that convert.
    pub fn converts(&mut self, a: N, b: N) -> P {
        self.pf(Pf::Along(a, [].into(), b), Of::Path(a, b))
    }

    /// The ends of a path that was noted with them.
    pub fn ends_of(&self, p: P) -> (N, N) {
        match self.proofs.row(p).of {
            Of::Path(a, b) => (a, b),
            _ => unreachable!("a path with its ends"),
        }
    }

    /// The same proof, noted as a path between these terms, with which its ends convert.
    pub fn as_path(&mut self, p: P, a: N, b: N) -> P {
        match self.proofs.row(p).of {
            Of::Path(x, y) if (x, y) == (a, b) => p,
            _ => self.pf(Pf::At(p, a, b), Of::Path(a, b)),
        }
    }

    pub fn sym(&mut self, p: P) -> P {
        let (a, b) = self.ends_of(p);
        match self.proofs.row(p).is {
            Pf::Refl(_) => p,
            Pf::Along(_, ref paths, _) if paths.is_empty() => self.converts(b, a),
            Pf::Sym(q) => q,
            _ => self.pf(Pf::Sym(p), Of::Path(b, a)),
        }
    }

    /// Joins one path or more, each of which begins where the one before ends.
    pub fn trans(&mut self, all: &[P]) -> P {
        let (a, b) = (self.ends_of(all[0]).0, self.ends_of(all[all.len() - 1]).1);
        match all {
            [p] => *p,
            _ => self.pf(Pf::Trans(all.into()), Of::Path(a, b)),
        }
    }

    /// `it`, an element of the type at which the path begins, at the type `to` at which it ends.
    pub fn moved(&mut self, path: P, it: P, to: Val) -> P {
        match self.proofs.row(path).is {
            Pf::Refl(_) => it,
            _ => self.pf(Pf::Moved(path, it), Of::Type(to)),
        }
    }

    pub fn absurd(&mut self, (p, empty): (P, Val), goal: Val) -> P {
        match empty == goal {
            true => p,
            false => self.pf(Pf::Absurd(p, empty, goal), Of::Type(goal)),
        }
    }

    pub fn lam(&mut self, under: Under, vars: &[V], body: P, of: Of) -> P {
        self.pf(Pf::Lam(under, vars.into(), body), of)
    }
}
