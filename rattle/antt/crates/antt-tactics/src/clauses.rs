// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A call read as the right side of the clause that its arguments fit (s4 §4.13, "Where it looks"; s6 R6.8.8). The clauses of `h` come from the type of
//! `h.@clauses`, a record of equations, so the recursive calls in a right side are still calls.

use crate::Tc;
use crate::calls::Reading;
use antt_values::{DefId, Lenv, Machine, Map, Node, Scope, Tag, Tm, Val, View};
use std::rc::Rc;

/// The clauses of a definition, read under given levels and symbols.
pub type Clauses = Map<(DefId, Lenv), Rc<[Clause]>>;

/// An equation under binders, from a call at patterns to the right side.
pub struct Clause {
    /// for each binder its value, if that is fixed, as a `let`'s or a proof's is; none for a variable
    lets: Vec<Option<Tm>>,
    /// the arguments on the left, with rigid variables put for the variables
    patterns: Vec<Val>,
    /// for each binder the level of its rigid variable; `u32::MAX` if it has a value
    levels: Vec<u32>,
    right: Tm,
}

/// A clause while it is matched against a call.
struct Fit<'x> {
    levels: &'x [u32],
    /// for each binder what stands for it; `NONE` until that is found
    found: Vec<Val>,
    /// the reading that opens the arguments; none: they are computed
    how: Option<Reading<'x>>,
}

impl Tc<'_, '_> {
    /// The definition that holds the written clauses of a function; of a sealed one, by the definition that holds its body.
    pub fn clauses_of(&mut self, d: DefId) -> Option<DefId> {
        (!self.locals.contains(&d)).then_some(())?;
        let holder = self.holder(d).unwrap_or(d);
        let kept = self.looks.clauses_of(self.m.outer_id(holder.0).1)?;
        Some(self.m.def_id(kept))
    }

    fn clauses_at(&mut self, d: DefId, lv: Lenv) -> Rc<[Clause]> {
        if let Some(known) = self.clauses.get(&(d, lv)) {
            return known.clone();
        }
        let ty = self.clauses_of(d).map(|it| self.m.type_text(it));
        let mut shared = Vec::new();
        let all = match ty.map(|ty| self.m.node(self.beneath_binders(ty, &mut shared))) {
            Some(Node::RecTy(_, equations)) => equations,
            _ => &[],
        };
        let clause = |(k, &equation)| {
            // (the record's earlier fields are binders too)
            let mut binders = shared.clone();
            binders.resize(shared.len() + k, Err(self.mk(Node::Star)));
            let equation = self.beneath_binders(equation, &mut binders);
            self.clause(d, lv, &binders, equation)
        };
        let all = Rc::from_iter(all.iter().enumerate().filter_map(clause));
        self.clauses.insert((d, lv), all.clone());
        all
    }

    /// What lies under the binders of a type. Each is added to `binders`: `Ok` of a variable's type, `Err` of a `let`'s value.
    fn beneath_binders(&self, mut ty: Tm, binders: &mut Vec<Result<Tm, Tm>>) -> Tm {
        loop {
            let binder;
            (binder, ty) = match self.m.node(ty) {
                Node::Pi(dom, cod) => (Ok(dom), cod),
                Node::Let(_, value, body) => (Err(value), body),
                _ => return ty,
            };
            binders.push(binder);
        }
    }

    /// The equation `it`, under the binders `over`, as a clause of `d`.
    fn clause(&mut self, d: DefId, lv: Lenv, over: &[Result<Tm, Tm>], it: Tm) -> Option<Clause> {
        let &[_, left, right] = self.m.terms.app(it)?.1 else {
            return None;
        };
        self.spend(over.len() as u64);
        let (at, mut values) = (Scope::empty(lv), Vec::new());
        let (mut lets, mut levels) = (Vec::new(), Vec::new());
        for &binder in over {
            let value = match binder {
                Ok(ty) if matches!(self.m.node(ty), Node::PrfSort(_)) => Some(self.mk(Node::Star)),
                binder => binder.err(),
            };
            let made = self.m.later_with(at, &values, value.or(binder.ok())?);
            let (level, x) = match value {
                Some(_) => (u32::MAX, made),
                None => self.rigid(made),
            };
            lets.push(value);
            levels.push(level);
            values.push(x);
        }
        let written = self.m.terms.applied(left).1;
        // (the definition that holds a sealed body may take a proof first)
        let proof = matches!(self.m.node(*written.first()?), Node::Star) && self.is_sealed(d);
        let patterns = written[usize::from(proof)..].iter();
        Some(Clause {
            patterns: patterns
                .map(|&p| self.m.later_with(at, &values, p))
                .collect(),
            lets,
            levels,
            right: self.under_its_own_name(d, right),
        })
    }

    /// The text with the sealed `d` in place of the definition that holds its body, and without the proof which that may take first.
    fn under_its_own_name(&mut self, d: DefId, t: Tm) -> Tm {
        fn named(m: &mut Machine, [d, holder]: [DefId; 2], t: Tm) -> Tm {
            m.meter.probe();
            m.rewrite(t, &mut |m, t, _| {
                let (f, args) = m.terms.app(t).unwrap_or((t, &[]));
                let (_, levels) = m.terms.def(f).filter(|it| it.0 == holder)?;
                let proof = (args.first()).is_some_and(|&it| matches!(m.node(it), Node::Star));
                let args = args[usize::from(proof)..].iter();
                let args = Vec::from_iter(args.map(|&a| named(m, [d, holder], a)));
                let f = m.reference(Node::Def(d, levels));
                Some(m.out().app(f, &args))
            })
        }
        let holder = self.holder(d);
        holder.map_or(t, |holder| named(self.m, [d, holder], t))
    }

    /// What the call reads as by the clause that its arguments fit. If that is again a call which fits a clause, it is read on.
    pub(crate) fn by_its_clause(&mut self, call: Val, how: Reading) -> Option<Val> {
        self.m.meter.probe();
        let mut it = self.by_one_clause(call, how)?;
        loop {
            let next = self.m.open(it);
            let may = next.tag() == Tag::Call && self.reads_by_clauses(next, how);
            match may.then(|| self.by_one_clause(next, how)).flatten() {
                Some(next) => it = next,
                None => return Some(it),
            }
        }
    }

    /// The number of the first clause that the call's arguments fit, as they compute.
    pub(crate) fn clause_that_fits(&mut self, call: Val) -> Option<usize> {
        let all = self.clauses_at(DefId(self.m.aux(call)), Lenv::of(self.m.part(call, 0)));
        all.iter().position(|it| self.fit(call, it, None).is_some())
    }

    /// What stands for the clause's variables.
    fn fit(&mut self, call: Val, it: &Clause, how: Option<Reading>) -> Option<Vec<Val>> {
        self.m.meter.probe();
        let (levels, found) = (&it.levels[..], vec![Val::NONE; it.levels.len()]);
        let (mut fit, args) = (Fit { levels, found, how }, self.m.parts(call).from(1));
        let mut all = it.patterns.iter().zip(args.iter());
        let fits = it.patterns.len() <= args.len() && all.all(|(&p, a)| self.fits(p, a, &mut fit));
        fits.then_some(fit.found)
    }

    fn by_one_clause(&mut self, call: Val, how: Reading) -> Option<Val> {
        self.m.meter.probe();
        let (lv, args) = (Lenv::of(self.m.part(call, 0)), self.m.parts(call).from(1));
        // (computing picks the clause; the reading then finds its variables, with their calls folded)
        let at = self.clause_that_fits(call)?;
        let clause = &self.clauses_at(DefId(self.m.aux(call)), lv)[at];
        let mut found = self.fit(call, clause, Some(how))?;
        self.spend(found.len() as u64);
        // (a variable that stands only in forced patterns is not found)
        let told = |tc: &Self, found: &[Val], t| {
            let mut free = tc.m.terms.all_free(t).into_iter();
            free.all(|x| found[found.len() - 1 - x as usize] != Val::NONE)
        };
        for (l, value) in clause.lets.iter().enumerate() {
            if let Some(value) = value.filter(|&t| told(self, &found[..l], t)) {
                found[l] = self.m.later_with(Scope::empty(lv), &found[..l], value);
            }
        }
        told(self, &found, clause.right).then_some(())?;
        let it = self.m.eval_with(Scope::empty(lv), &found, clause.right);
        Some(self.m.apps(it, args.from(clause.patterns.len()).iter()))
    }

    /// Whether `v` fits the pattern. A pattern that comes to no variable, constructor, record or literal is forced by the types, and so fits.
    fn fits(&mut self, pattern: Val, v: Val, fit: &mut Fit) -> bool {
        self.m.deeper();
        self.spend(1);
        let pattern = self.m.force(pattern);
        let opened = |tc: &mut Self| match fit.how {
            Some(how) => tc.head_form(v, how),
            None => tc.m.force(v),
        };
        match self.m.view(pattern) {
            View::Var(level) => {
                let at = fit.levels.iter().position(|&it| it == level);
                if let Some(slot) = at.map(|k| &mut fit.found[k]).filter(|it| **it == Val::NONE) {
                    *slot = v;
                }
                true
            }
            View::Rec(labels, patterns) => {
                let v = opened(self);
                let own = if v.neutral() { self.own_type(v) } else { None };
                let own = own.map(|ty| self.m.force(ty));
                let its = match self.m.view(v) {
                    View::Rec(its, _) => Some(its),
                    _ => own.and_then(|ty| Some(self.m.record_fields(ty)?.2)),
                };
                let mut all = patterns.iter().zip(self.m.terms.labels(labels));
                its == Some(labels)
                    && all.all(|(p, &label)| {
                        let field = self.m.proj(v, label);
                        self.fits(p, field, fit)
                    })
            }
            View::Con(..) | View::Nat(_) | View::Big | View::Char(_) | View::Str => {
                let v = opened(self);
                if Machine::is_literal(v) && Machine::is_literal(pattern) {
                    return self.m.same_literal(v, pattern);
                }
                let both = self.m.as_con(v).zip(self.m.as_con(pattern));
                both.is_some_and(|((c, fields), (d, patterns))| {
                    let mut all = patterns.iter().zip(fields.iter());
                    c == d && all.all(|(p, a)| self.fits(p, a, fit))
                })
            }
            _ => true,
        }
    }
}
