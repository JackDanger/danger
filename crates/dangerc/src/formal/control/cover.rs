//! Facts that count: every number in a range is held by some process of a set, so the range is no
//! longer than the set is large.
//!
//! The first half is an invariant that a step can break, checked at one arbitrary number. The
//! process that held the number before the step is the one that takes it or any other, and a set
//! too large to enumerate always has a slot for that other one. So the check may assume that some
//! slot held this one number, and of every other such fact only what the count says.

use super::eval::{Eval, Val};
use super::facts::{Arith, Atom, Fact, Reader, Shape, View, Word};
use super::steps::System;
use super::syntax::{Expr, ExprKind};
use super::term::{Terms, T};

/// `from <= j < to` implies that a process of the set has `j` in its local, and is at none of the
/// positions in `away`: there the local is not in use.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Cover {
    pub set: usize,
    pub local: String,
    pub away: Vec<u64>,
    pub from: Word,
    pub to: Word,
}

pub const LONG: Shape = Shape::Int(64, false);

impl Cover {
    pub fn fact(self) -> Fact {
        Fact::new(Vec::new(), Vec::new(), vec![Atom::Cover(self)])
    }

    pub fn of(fact: &Fact) -> Option<&Cover> {
        if let [Atom::Cover(cover)] = &fact.any[..] {
            Some(cover)
        } else {
            None
        }
    }

    pub fn ends(&self, terms: &mut Terms, system: &System<'_>, view: &View) -> Option<(T, T)> {
        let reader = Reader {
            system,
            view,
            picked: &[],
            cells: &[],
            told: None,
        };
        Some((
            reader.word(terms, &self.from, Some(LONG))?.0,
            reader.word(terms, &self.to, Some(LONG))?.0,
        ))
    }

    /// What it implies of the range's length.
    pub fn bound(&self, terms: &mut Terms, system: &System<'_>, view: &View) -> Option<T> {
        let (from, to) = self.ends(terms, system, view)?;
        let shape = &system.world.procs[self.set];
        let empty = terms.cmp("bvule", to, from);
        let size = if terms.as_bv(shape.lo) == Some(0) {
            shape.hi
        } else {
            let none = terms.cmp("bvule", shape.hi, shape.lo);
            let (zero, size) = (terms.bv(64, 0), terms.bin("bvsub", shape.hi, shape.lo));
            terms.ite(none, zero, size)
        };
        let end = terms.bin("bvadd", from, size);
        let (wraps, short) = (terms.cmp("bvult", end, from), terms.cmp("bvule", to, end));
        Some(terms.or(&[empty, wraps, short]))
    }

    /// What it says of the number `at`.
    pub fn at(&self, terms: &mut Terms, system: &System<'_>, view: &View, at: T) -> Option<T> {
        let (from, to) = self.ends(terms, system, view)?;
        let (above, below) = (terms.cmp("bvule", from, at), terms.cmp("bvult", at, to));
        let mut any = vec![terms.not(above), terms.not(below)];
        for (slot, state) in view
            .slots
            .iter()
            .zip(&system.state.slots)
            .filter(|(_, s)| s.set == self.set)
        {
            let (held, shape) = *slot.locals.get(&self.local)?;
            if shape != LONG {
                return None;
            }
            let same = terms.eq(held, at);
            let mut all = vec![state.exists, same];
            for at in &self.away {
                let at = terms.bv(16, *at);
                let there = terms.eq(slot.pc, at);
                all.push(terms.not(there));
            }
            any.push(terms.and(&all));
        }
        Some(terms.or(&any))
    }

    /// Whether `other` says the same of fewer processes, and so follows from this.
    pub fn implies(&self, other: &Cover) -> bool {
        let same = (self.set, &self.local, &self.from, &self.to)
            == (other.set, &other.local, &other.from, &other.to);
        same && other.away.iter().all(|at| self.away.contains(at))
    }

    /// That a step keeps it at the number `at`, about which nothing may be known.
    pub fn kept(
        &self,
        terms: &mut Terms,
        system: &System<'_>,
        before: &View,
        after: &View,
        at: T,
    ) -> Option<T> {
        let (before, after) = (
            self.at(terms, system, before, at)?,
            self.at(terms, system, after, at)?,
        );
        Some(terms.implies(before, after))
    }

    /// The cover that a predicate states, if it is one.
    pub fn stated(terms: &mut Terms, system: &System<'_>, view: &View, e: &Expr) -> Option<Cover> {
        let (range, number, inner) = quantifier(e, "all")?;
        let ExprKind::Range(from, to, false) = &*range.kind else {
            return None;
        };
        let taken = |name: &String| {
            view.globals.contains_key(name)
                || system.world.constants.contains_key(name)
                || system.world.procs.iter().any(|p| p.name == *name)
        };
        if taken(number) {
            return None;
        }
        let (from, to) = (
            word(terms, system, view, from)?,
            word(terms, system, view, to)?,
        );
        let (domain, member, body) = quantifier(inner, "any")?;
        if taken(member) {
            return None;
        }
        let set = match &*domain.kind {
            ExprKind::Name(name) => system.world.procs.iter().position(|p| p.name == *name)?,
            ExprKind::Range(..) => process(
                body,
                &|e| matches!(&*e.kind, ExprKind::Name(n) if n == member),
            )
            .and_then(|name| system.world.procs.iter().position(|p| p.name == name))?,
            _ => return None,
        };
        let whole = match &*domain.kind {
            ExprKind::Range(lo, hi, false) => {
                let reader = Reader {
                    system,
                    view,
                    picked: &[],
                    cells: &[],
                    told: None,
                };
                let (lo, hi) = (
                    word(terms, system, view, lo)?,
                    word(terms, system, view, hi)?,
                );
                let (lo, hi) = (
                    reader.word(terms, &lo, Some(LONG))?.0,
                    reader.word(terms, &hi, Some(LONG))?.0,
                );
                (lo, hi) == (system.world.procs[set].lo, system.world.procs[set].hi)
            }
            ExprKind::Range(..) => false,
            _ => true,
        };
        let mut parts = Vec::new();
        conjuncts(body, &mut parts);
        let same = |e: &&&Expr| matches!(&*e.kind, ExprKind::Binary(op, a, b) if op == "==" && [a, b].iter().any(|e| matches!(&*e.kind, ExprKind::Name(n) if n == number)));
        let body: &Expr = parts.iter().find(same)?;
        let rest: Vec<&Expr> = parts
            .iter()
            .copied()
            .filter(|p| !std::ptr::eq(*p, body))
            .collect();
        let ExprKind::Binary(op, a, b) = &*body.kind else {
            return None;
        };
        let is = |e: &Expr| matches!(&*e.kind, ExprKind::Name(n) if n == number);
        let held = if is(b) {
            a
        } else if is(a) {
            b
        } else {
            return None;
        };
        let ExprKind::Field(of, local) = &*held.kind else {
            return None;
        };
        let mine = match &*of.kind {
            ExprKind::Name(n) => n == member && matches!(&*domain.kind, ExprKind::Name(_)),
            ExprKind::Index(base, index) => {
                matches!(&*base.kind, ExprKind::Name(n) if *n == system.world.procs[set].name)
                    && matches!(&*index.kind, ExprKind::Name(n) if n == member)
            }
            _ => false,
        };
        let slot = system.state.slots.iter().position(|s| s.set == set)?;
        let long = view.slots[slot]
            .locals
            .get(local)
            .is_some_and(|l| l.1 == LONG);
        if !(whole && op == "==" && mine && long && member != number) {
            return None;
        }
        let mut away = Vec::new();
        for at in positions(system, set) {
            let mut state = system.state.clone();
            state.slots[slot].pc = terms.bv(16, at);
            for part in &rest {
                let index = state.slots[slot].index;
                let who = if matches!(&*domain.kind, ExprKind::Name(_)) {
                    Val::Proc(slot)
                } else {
                    Val::Int {
                        signed: false,
                        t: index,
                    }
                };
                let mut e = Eval::new(&system.world, terms, state.clone());
                e.path.push(state.slots[slot].exists);
                let Ok(Val::Bool(t)) = e.bind(member, who, part) else {
                    return None;
                };
                if !e.sites.is_empty() {
                    return None;
                }
                match terms.as_bool(t) {
                    Some(true) => {}
                    Some(false) => away.push(at),
                    None => return None,
                }
            }
        }
        away.dedup();
        Some(Cover {
            set,
            local: local.clone(),
            away,
            from,
            to,
        })
    }
}

/// The domain, name and body of `e` if it is the quantifier `which`.
fn quantifier<'e>(e: &'e Expr, which: &str) -> Option<(&'e Expr, &'e String, &'e Expr)> {
    match &*e.kind {
        ExprKind::Method(domain, name, args) if name == which => match args
            .first()
            .map(|a| &*a.kind)
        {
            Some(ExprKind::Closure(var, body)) if args.len() == 1 => {
                let domain = match &*domain.kind {
                    ExprKind::Method(of, name, none) if name == "into_iter" && none.is_empty() => {
                        of
                    }
                    _ => domain,
                };
                Some((domain, var, plain(body)))
            }
            _ => None,
        },
        ExprKind::Block(b) if b.stmts.is_empty() => quantifier(b.value.as_ref()?, which),
        _ => None,
    }
}

fn conjuncts<'e>(e: &'e Expr, out: &mut Vec<&'e Expr>) {
    match &*plain(e).kind {
        ExprKind::Binary(op, a, b) if op == "&&" => {
            conjuncts(a, out);
            conjuncts(b, out);
        }
        _ => out.push(plain(e)),
    }
}

/// Every place where a process of the set may stand.
pub fn positions(system: &System<'_>, set: usize) -> Vec<u64> {
    let places = system.locations[set]
        .iter()
        .enumerate()
        .filter(|(_, l)| l.boundary)
        .map(|(k, _)| k as u64);
    places.chain([system.world.procs[set].done]).collect()
}

fn plain(e: &Expr) -> &Expr {
    match &*e.kind {
        ExprKind::Block(b) if b.stmts.is_empty() => b.value.as_ref().map_or(e, plain),
        _ => e,
    }
}

/// The process set whose member `index` names in `set[index].local == j`.
fn process(e: &Expr, index: &dyn Fn(&Expr) -> bool) -> Option<String> {
    match &*e.kind {
        ExprKind::Binary(_, a, b) => process(a, index).or_else(|| process(b, index)),
        ExprKind::Field(of, _) => process(of, index),
        ExprKind::Index(base, at) if index(at) => {
            if let ExprKind::Name(n) = &*base.kind {
                Some(n.clone())
            } else {
                None
            }
        }
        _ => None,
    }
}

/// A sum of shared words, params and numbers of 64 bits.
fn word(terms: &Terms, system: &System<'_>, view: &View, e: &Expr) -> Option<Word> {
    match &*e.kind {
        ExprKind::Int(n, None) => u64::try_from(*n).ok().map(Word::Number),
        ExprKind::Int(n, Some(ty)) if ty == "u64" || ty == "usize" => {
            u64::try_from(*n).ok().map(Word::Number)
        }
        ExprKind::Cast(e, ty) if ty == "u64" || ty == "usize" => word(terms, system, view, e),
        ExprKind::Binary(op, a, b) if op == "+" => sum(terms, system, view, a, b),
        ExprKind::Method(a, name, args) if name == "wrapping_add" => match &args[..] {
            [b] => sum(terms, system, view, a, b),
            _ => None,
        },
        ExprKind::Field(..) | ExprKind::Name(_) => {
            let name = path(e)?;
            if view.globals.get(&name).is_some_and(|l| l.1 == LONG) {
                return Some(Word::Global(name));
            }
            match system.world.constants.get(&name)? {
                Val::Int { signed: false, t } if terms.width(*t) == 64 => {
                    terms.as_bv(*t).map(Word::Number).or_else(|| {
                        system
                            .params
                            .iter()
                            .any(|p| p.0 == name)
                            .then_some(Word::Param(name))
                    })
                }
                Val::Lit(n) => u64::try_from(*n).ok().map(Word::Number),
                _ => None,
            }
        }
        _ => None,
    }
}

fn sum(terms: &Terms, system: &System<'_>, view: &View, a: &Expr, b: &Expr) -> Option<Word> {
    Some(Word::Op(
        Arith::Plus,
        Box::new(word(terms, system, view, a)?),
        Box::new(word(terms, system, view, b)?),
    ))
}

fn path(e: &Expr) -> Option<String> {
    match &*e.kind {
        ExprKind::Name(n) => Some(n.clone()),
        ExprKind::Field(base, field) => Some(format!("{}.{field}", path(base)?)),
        _ => None,
    }
}
