//! Facts that count: every number in a range is held by some process of a set, so the range is no
//! longer than the set is large.
//!
//! The first half is an invariant that a step can break, checked at one arbitrary number. The
//! process that held the number before the step is the one that takes it or any other, and a set
//! too large to enumerate always has a slot for that other one. So the check may assume that some
//! slot held this one number, and of every other such fact only what the count says.

use super::eval::{visit, Eval, State, Val};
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

/// The slots of a set too large to enumerate, besides that of the process that moves.
const OTHERS: usize = 2;

impl Cover {
    pub fn fact(self) -> Fact {
        Fact::new(Vec::new(), Vec::new(), vec![Atom::Cover(self)])
    }

    pub fn of(fact: &Fact) -> Option<&Cover> {
        if let [Atom::Cover(cover)] = &fact.any[..] { Some(cover) } else { None }
    }

    /// The type of the numbers, which has no sign.
    pub fn shape(&self, system: &System<'_>, view: &View) -> Option<Shape> {
        let slot = system.state.slots.iter().position(|s| s.set == self.set)?;
        view.slots[slot].locals.get(&self.local).map(|l| l.1).filter(|s| matches!(s, Shape::Int(_, false)))
    }

    pub fn ends(&self, terms: &mut Terms, system: &System<'_>, view: &View) -> Option<(T, T)> {
        let shape = self.shape(system, view)?;
        let reader = Reader { system, view, picked: &[], cells: &[], told: None };
        let ends = [&self.from, &self.to].map(|w| reader.word(terms, w, Some(shape)).filter(|w| w.1 == shape));
        let [from, to] = ends;
        Some((from?.0, to?.0))
    }

    /// What it implies of the range's length.
    pub fn bound(&self, terms: &mut Terms, system: &System<'_>, view: &View) -> Option<T> {
        let (from, to) = self.ends(terms, system, view)?;
        Some(short(terms, system, self.set, (from, to)))
    }

    /// What it says of the number `at`.
    pub fn at(&self, terms: &mut Terms, system: &System<'_>, view: &View, at: T) -> Option<T> {
        let (from, to) = self.ends(terms, system, view)?;
        let at = terms.resize(at, terms.width(from), false);
        let (above, below) = (terms.cmp("bvule", from, at), terms.cmp("bvult", at, to));
        let mut any = vec![terms.not(above), terms.not(below)];
        for (slot, state) in view.slots.iter().zip(&system.state.slots).filter(|(_, s)| s.set == self.set) {
            let held = slot.locals.get(&self.local)?.0;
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
        let same = (self.set, &self.local, &self.from, &self.to) == (other.set, &other.local, &other.from, &other.to);
        same && other.away.iter().all(|at| self.away.contains(at))
    }

    /// That a step keeps it at the number `at`, about which nothing may be known.
    pub fn kept(&self, terms: &mut Terms, system: &System<'_>, before: &View, after: &View, at: T) -> Option<T> {
        let (before, after) = (self.at(terms, system, before, at)?, self.at(terms, system, after, at)?);
        Some(terms.implies(before, after))
    }

    /// The cover that a predicate states, if it is one.
    pub fn stated(terms: &mut Terms, system: &System<'_>, view: &View, e: &Expr) -> Option<Cover> {
        let (range, number, inner) = quantifier(e, "all")?;
        let ExprKind::Range(from, to, false) = &*range.kind else { return None };
        let taken = |name: &String| view.globals.contains_key(name) || system.world.constants.contains_key(name) || system.world.procs.iter().any(|p| p.name == *name);
        if taken(number) {
            return None;
        }
        let (domain, member, body) = quantifier(inner, "any")?;
        if taken(member) {
            return None;
        }
        let set = match &*domain.kind {
            ExprKind::Name(name) => system.world.procs.iter().position(|p| p.name == *name)?,
            ExprKind::Range(..) => process(body, &|e| matches!(&*e.kind, ExprKind::Name(n) if n == member)).and_then(|name| system.world.procs.iter().position(|p| p.name == name))?,
            _ => return None,
        };
        let whole = match &*domain.kind {
            ExprKind::Range(lo, hi, false) => {
                let reader = Reader { system, view, picked: &[], cells: &[], told: None };
                let (lo, hi) = (word(terms, system, view, LONG, lo)?, word(terms, system, view, LONG, hi)?);
                let (lo, hi) = (reader.word(terms, &lo, Some(LONG))?.0, reader.word(terms, &hi, Some(LONG))?.0);
                (lo, hi) == (system.world.procs[set].lo, system.world.procs[set].hi)
            }
            ExprKind::Range(..) => false,
            _ => true,
        };
        let mut parts = Vec::new();
        conjuncts(body, &mut parts);
        let same = |e: &&&Expr| matches!(&*e.kind, ExprKind::Binary(op, a, b) if op == "==" && [a, b].iter().any(|e| matches!(&*e.kind, ExprKind::Name(n) if n == number)));
        let body: &Expr = parts.iter().find(same)?;
        let rest: Vec<&Expr> = parts.iter().copied().filter(|p| !std::ptr::eq(*p, body)).collect();
        let ExprKind::Binary(op, a, b) = &*body.kind else { return None };
        let is = |e: &Expr| matches!(&*e.kind, ExprKind::Name(n) if n == number);
        let held = if is(b) { a } else if is(a) { b } else { return None };
        let ExprKind::Field(of, local) = &*held.kind else { return None };
        let mine = match &*of.kind {
            ExprKind::Name(n) => n == member && matches!(&*domain.kind, ExprKind::Name(_)),
            ExprKind::Index(base, index) => {
                matches!(&*base.kind, ExprKind::Name(n) if *n == system.world.procs[set].name) && matches!(&*index.kind, ExprKind::Name(n) if n == member)
            }
            _ => false,
        };
        let slot = system.state.slots.iter().position(|s| s.set == set)?;
        if !(whole && op == "==" && mine && member != number) {
            return None;
        }
        let shape = view.slots[slot].locals.get(local)?.1;
        let (from, to) = (word(terms, system, view, shape, from)?, word(terms, system, view, shape, to)?);
        let mut away = Vec::new();
        for at in positions(system, set) {
            let mut state = system.state.clone();
            state.slots[slot].pc = terms.bv(16, at);
            for part in &rest {
                let index = state.slots[slot].index;
                let who = if matches!(&*domain.kind, ExprKind::Name(_)) { Val::Proc(slot) } else { Val::Int { signed: false, t: index } };
                let mut e = Eval::new(&system.world, terms, state.clone());
                e.path.push(state.slots[slot].exists);
                let Ok(Val::Bool(t)) = e.bind(member, who, part) else { return None };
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
        Some(Cover { set, local: local.clone(), away, from, to })
    }
}

/// That a range is empty or no longer than the set is large. The numbers have no sign.
fn short(terms: &mut Terms, system: &System<'_>, set: usize, (from, to): (T, T)) -> T {
    let (from, to) = (terms.resize(from, 64, false), terms.resize(to, 64, false));
    let shape = &system.world.procs[set];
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
    terms.or(&[empty, wraps, short])
}

/// A claim that every number of a range is held. One condition on the holder gives its number, so
/// no process holds two, and any others may read what they like of it.
#[derive(Clone, Debug)]
pub enum Stated {
    Plain(Cover),
    Any(Held),
}

#[derive(Clone, Debug)]
pub struct Held {
    set: usize,
    /// Whether the member is named itself, and not by its index.
    itself: bool,
    number: String,
    member: String,
    from: Expr,
    to: Expr,
    body: Expr,
    /// The same without the other conditions, if a fact can say it.
    like: Option<Cover>,
}

/// How a claim that counts may follow at one number, after a step, from a fact that counts.
#[derive(Clone, Debug)]
pub struct Implied {
    /// Stands for the claim at that number.
    pub flag: T,
    /// For each slot of the set, that it passes the claim's conditions if it holds the number.
    pub each: Vec<(usize, T)>,
}

impl Stated {
    pub fn of(terms: &mut Terms, system: &System<'_>, view: &View, e: &Expr) -> Option<Stated> {
        if let Some(cover) = Cover::stated(terms, system, view, e) {
            return Some(Stated::Plain(cover));
        }
        let held = Held::stated(terms, system, view, e)?;
        held.at(terms, system, &system.state, None)?;
        Some(Stated::Any(held))
    }

    /// Whether it may follow from `cover`: at once, or if each holder passes the other conditions.
    pub fn follows(&self, cover: &Cover) -> bool {
        match self {
            Stated::Plain(mine) => cover.implies(mine),
            Stated::Any(held) => held.like.as_ref().is_some_and(|like| cover.implies(like)),
        }
    }

    /// What there is to show at `at` after a step, for it to follow there from a fact.
    pub fn implied(&self, terms: &mut Terms, system: &System<'_>, (view, state): (&View, &State), at: T) -> Implied {
        let flag = terms.fresh("implied", super::term::BOOL);
        let mut each = Vec::new();
        if let Stated::Any(held @ Held { like: Some(like), .. }) = self {
            if let Some(ways) = held.ways(terms, system, state, Some(at)) {
                let slots = (0..state.slots.len()).filter(|k| state.slots[*k].set == held.set);
                for (slot, way) in slots.zip(&ways[2..]) {
                    let Some((mine, _)) = view.slots[slot].locals.get(&like.local).copied() else { continue };
                    let at = terms.resize(at, terms.width(mine), false);
                    let holds = terms.eq(mine, at);
                    let holds = terms.and(&[view.slots[slot].exists, holds]);
                    let holds = terms.not(holds);
                    each.push((slot, terms.or(&[ways[0], ways[1], holds, *way])));
                }
            }
        }
        Implied { flag, each }
    }

    /// What `cover` says of it, where `after` is the state that both speak of. The claim's own proof
    /// takes one slot for who held the number before, and a slot that fails here is another. A set has
    /// two besides the process that moves.
    pub fn told(&self, terms: &mut Terms, system: &System<'_>, after: &View, implied: &Implied, cover: &Cover) -> Option<T> {
        if !self.follows(cover) {
            return None;
        }
        let Stated::Any(held) = self else { return Some(implied.flag) };
        let slots = if system.world.procs[held.set].symbolic { OTHERS + 1 } else { 0 };
        if implied.each.is_empty() || implied.each.len() < slots {
            return None;
        }
        let mut all = Vec::new();
        for (slot, passes) in &implied.each {
            let mut any = vec![*passes];
            for at in &cover.away {
                let at = terms.bv(16, *at);
                any.push(terms.eq(after.slots[*slot].pc, at));
            }
            all.push(terms.or(&any));
        }
        let all = terms.and(&all);
        Some(terms.implies(all, implied.flag))
    }

    pub fn plain(&self) -> Option<&Cover> {
        if let Stated::Plain(cover) = self { Some(cover) } else { None }
    }

    pub fn bound(&self, terms: &mut Terms, system: &System<'_>, (view, state): (&View, &State)) -> Option<T> {
        match self {
            Stated::Plain(cover) => cover.bound(terms, system, view),
            Stated::Any(held) => {
                let ends = held.ends(terms, system, state)?;
                Some(short(terms, system, held.set, ends))
            }
        }
    }

    /// That a step keeps it at the number `at`, about which nothing may be known.
    pub fn kept(&self, terms: &mut Terms, system: &System<'_>, before: (&View, &State), after: (&View, &State), at: T) -> Option<T> {
        match self {
            Stated::Plain(cover) => cover.kept(terms, system, before.0, after.0, at),
            Stated::Any(held) => {
                let (before, after) = (held.at(terms, system, before.1, Some(at))?, held.at(terms, system, after.1, Some(at))?);
                Some(terms.implies(before, after))
            }
        }
    }
}

impl Held {
    fn stated(terms: &mut Terms, system: &System<'_>, view: &View, e: &Expr) -> Option<Held> {
        let (range, number, inner) = quantifier(e, "all")?;
        let ExprKind::Range(from, to, false) = &*range.kind else { return None };
        let (domain, member, body) = quantifier(inner, "any")?;
        let named = |name: &String| system.world.procs.iter().position(|p| p.name == *name);
        let taken = |name: &String| view.globals.contains_key(name) || system.world.constants.contains_key(name) || named(name).is_some();
        if number == member || taken(number) || taken(member) {
            return None;
        }
        let (set, itself) = match &*domain.kind {
            ExprKind::Name(name) => (named(name)?, true),
            ExprKind::Range(lo, hi, false) => {
                let set = named(&process(body, &|e| matches!(&*e.kind, ExprKind::Name(n) if n == member))?)?;
                let reader = Reader { system, view, picked: &[], cells: &[], told: None };
                let ends = [lo, hi].map(|e| word(terms, system, view, LONG, e).and_then(|w| reader.word(terms, &w, Some(LONG))).map(|t| t.0));
                let shape = &system.world.procs[set];
                if ends != [Some(shape.lo), Some(shape.hi)] {
                    return None;
                }
                (set, false)
            }
            _ => return None,
        };
        let mut parts = Vec::new();
        conjuncts(body, &mut parts);
        let is = |e: &Expr| matches!(&*e.kind, ExprKind::Name(n) if n == number);
        let gives = |e: &Expr| {
            let mut free = true;
            visit(e, &mut |e| free &= !is(e) && !matches!(&*e.kind, ExprKind::Macro(..)));
            free
        };
        let one = |e: &&Expr| matches!(&*e.kind, ExprKind::Binary(op, a, b) if op == "==" && (is(a) && gives(b) || is(b) && gives(a)));
        let one = parts.iter().find(|e| one(e))?;
        let alone = |e: &Expr, name: &str, var: &str, body: &Expr| Expr {
            line: e.line,
            kind: Box::new(ExprKind::Method(e.clone(), name.into(), vec![Expr { line: e.line, kind: Box::new(ExprKind::Closure(var.into(), body.clone())) }])),
        };
        let like = Cover::stated(terms, system, view, &alone(range, "all", number, &alone(domain, "any", member, one)));
        Some(Held { like, set, itself, number: number.clone(), member: member.clone(), from: from.clone(), to: to.clone(), body: body.clone() })
    }

    fn ends(&self, terms: &mut Terms, system: &System<'_>, state: &State) -> Option<(T, T)> {
        let mut e = Eval::new(&system.world, terms, state.clone());
        let (from, to) = (e.expr(&self.from).ok()?, e.expr(&self.to).ok()?);
        if !matches!((&from, &to), (Val::Int { signed: false, .. }, _) | (_, Val::Int { signed: false, .. })) {
            return None;
        }
        let (_, from, to) = e.range(from, to, self.from.line).ok()?;
        exact(&e).then_some((from, to))
    }

    /// What it says of the number `at`, or of any. It has no answer where the claim has none, or
    /// would only be approximate.
    fn at(&self, terms: &mut Terms, system: &System<'_>, state: &State, at: Option<T>) -> Option<T> {
        let any = self.ways(terms, system, state, at)?;
        Some(terms.or(&any))
    }

    /// That the number is outside of the range on each side, and that each slot of the set holds it.
    fn ways(&self, terms: &mut Terms, system: &System<'_>, state: &State, at: Option<T>) -> Option<Vec<T>> {
        let (from, to) = self.ends(terms, system, state)?;
        let width = terms.width(from);
        let at = match at {
            Some(at) => terms.resize(at, width, false),
            None => from,
        };
        let (above, below) = (terms.cmp("bvule", from, at), terms.cmp("bvult", at, to));
        let mut any = vec![terms.not(above), terms.not(below)];
        for slot in (0..state.slots.len()).filter(|k| state.slots[*k].set == self.set) {
            let (exists, index) = (state.slots[slot].exists, state.slots[slot].index);
            let who = if self.itself { Val::Proc(slot) } else { Val::Int { signed: false, t: index } };
            let mut e = Eval::new(&system.world, terms, state.clone());
            e.path.push(exists);
            e.scopes.push([(self.number.clone(), Val::Int { signed: false, t: at })].into());
            let Ok(Val::Bool(t)) = e.bind(&self.member, who, &self.body) else { return None };
            if !exact(&e) {
                return None;
            }
            any.push(terms.and(&[exists, t]));
        }
        Some(any)
    }
}

/// Whether what was read is the value itself, with nothing assumed and nowhere to fail.
pub fn exact(e: &Eval<'_>) -> bool {
    e.sites.is_empty() && e.risks.is_empty() && e.spared.is_empty() && e.facts.is_empty() && e.skolems.is_empty() && !e.partial && !e.sought && !e.drawn
}

/// The domain, name and body of `e` if it is the quantifier `which`.
fn quantifier<'e>(e: &'e Expr, which: &str) -> Option<(&'e Expr, &'e String, &'e Expr)> {
    match &*e.kind {
        ExprKind::Method(domain, name, args) if name == which => match args.first().map(|a| &*a.kind) {
            Some(ExprKind::Closure(var, body)) if args.len() == 1 => {
                let domain = match &*domain.kind {
                    ExprKind::Method(of, name, none) if name == "into_iter" && none.is_empty() => of,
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
    let places = system.locations[set].iter().enumerate().filter(|(_, l)| l.boundary).map(|(k, _)| k as u64);
    places.chain([system.world.procs[set].done]).collect()
}

fn plain(e: &Expr) -> &Expr {
    match &*e.kind {
        ExprKind::Block(b) if b.stmts.is_empty() => b.value.as_ref().map_or(e, plain),
        _ => e,
    }
}

/// The process set whose member `index` names in `set[index]`.
fn process(e: &Expr, index: &dyn Fn(&Expr) -> bool) -> Option<String> {
    let mut found = None;
    visit(e, &mut |e| {
        if let ExprKind::Index(base, at) = &*e.kind {
            if let (true, None, ExprKind::Name(n)) = (index(at), &found, &*base.kind) {
                found = Some(n.clone());
            }
        }
    });
    found
}

/// A sum of shared words, params and numbers of the unsigned type `shape`.
fn word(terms: &Terms, system: &System<'_>, view: &View, shape: Shape, e: &Expr) -> Option<Word> {
    let Shape::Int(width, false) = shape else { return None };
    let fits = |n: i128| u64::try_from(n).ok().filter(|n| width >= 64 || n >> width == 0).map(Word::Number);
    let mine = |ty: &str| if ty == "usize" { width == 64 } else { ty.strip_prefix('u').is_some_and(|w| w.parse() == Ok(width)) };
    let sum = |a: &Expr, b: &Expr| Some(Word::Op(Arith::Plus, Box::new(word(terms, system, view, shape, a)?), Box::new(word(terms, system, view, shape, b)?)));
    match &*e.kind {
        ExprKind::Int(n, None) => fits(*n),
        ExprKind::Int(n, Some(ty)) if mine(ty) => fits(*n),
        ExprKind::Cast(e, ty) if mine(ty) => word(terms, system, view, shape, e),
        ExprKind::Binary(op, a, b) if op == "+" => sum(a, b),
        ExprKind::Method(a, name, args) if name == "wrapping_add" => match &args[..] {
            [b] => sum(a, b),
            _ => None,
        },
        ExprKind::Field(..) | ExprKind::Name(_) => {
            let name = path(e)?;
            if view.globals.get(&name).is_some_and(|l| l.1 == shape) {
                return Some(Word::Global(name));
            }
            match system.world.constants.get(&name)? {
                Val::Int { signed: false, t } if terms.width(*t) == width => {
                    terms.as_bv(*t).map(Word::Number).or_else(|| system.params.iter().any(|p| p.0 == name).then_some(Word::Param(name)))
                }
                Val::Lit(n, _) => fits(*n),
                _ => None,
            }
        }
        _ => None,
    }
}

fn path(e: &Expr) -> Option<String> {
    match &*e.kind {
        ExprKind::Name(n) => Some(n.clone()),
        ExprKind::Field(base, field) => Some(format!("{}.{field}", path(base)?)),
        _ => None,
    }
}
