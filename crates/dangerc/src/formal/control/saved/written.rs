//! Writes the engine's facts and states in the syntax that [`super::super::eval::Eval`] reads back.

use std::collections::BTreeSet;

use super::super::cover::LONG;
use super::super::eval::ProcShape;
use super::super::facts::{choices, view, Arith, Atom, Fact, Order, Shape, View, Who, Word};
use super::super::steps::witness::ghostly;
use super::super::steps::System;
use super::super::term::{signed, Terms};

/// Names for the processes and the array cell that a fact quantifies over.
#[derive(Default)]
pub struct Names {
    roles: Vec<String>,
    /// Write a fact about one process of a set as a fact about each of them.
    pub general: bool,
}

impl Names {
    /// Letters that the program uses for nothing a predicate can read.
    pub fn new(system: &System<'_>) -> Self {
        let world = &system.world;
        let mut taken: BTreeSet<&str> = world.constants.keys().chain(world.functions.keys()).map(String::as_str).collect();
        taken.extend(system.state.globals.keys().map(String::as_str));
        taken.extend(world.procs.iter().map(|p| p.name.as_str()));
        taken.extend(world.weak.iter().map(String::as_str));
        let letters = (b'a'..=b'z').map(|c| char::from(c).to_string());
        let roles = letters.chain((0..).map(|n| format!("p{n}"))).filter(|n| !taken.contains(n.as_str())).take(3).collect();
        Names { roles, general: false }
    }

    pub fn role(&self, k: usize) -> &str {
        &self.roles[k]
    }

    /// The process in `slot`, which plays `role` if its set is too large to name each member.
    pub fn process(&self, terms: &Terms, system: &System<'_>, slot: usize, role: usize) -> String {
        let slot = &system.state.slots[slot];
        let shape = &system.world.procs[slot.set];
        match (&shape.domain, terms.as_bv(slot.index)) {
            (None, _) => shape.name.clone(),
            (Some(_), Some(n)) if !shape.symbolic && !self.general => format!("{}[{n}]", shape.name),
            _ => format!("{}[{}]", shape.name, self.role(role)),
        }
    }
}

pub fn text_of(literal: &str) -> String {
    format!("\"{}\"", literal.replace('\\', "\\\\").replace('"', "\\\""))
}

/// `who` standing at position `at` of the set `set`.
pub fn standing(shape: &ProcShape, who: &str, at: u64) -> String {
    match shape.places.iter().find(|p| p.at == at) {
        None => format!("{who}.done()"),
        Some(p) => match (&p.label, p.nth) {
            (Some(label), _) => format!("{who}.at({label})"),
            (None, None) => format!("{who}.at({})", text_of(&p.statement)),
            (None, Some(n)) => format!("{who}.at({}, {n})", text_of(&p.statement)),
        },
    }
}

/// What must hold for the leaf `name` to have a meaning: the options and results above it.
pub fn guards(name: &str, whole: impl Fn(&str) -> String, known: impl Fn(&str) -> bool) -> Vec<String> {
    let mut out = Vec::new();
    for (at, found) in name.match_indices(".unwrap") {
        let above = &name[..at];
        if name[at + found.len()..].starts_with("_err") {
            out.push(format!("!{}.is_ok()", whole(above)));
        } else if known(&format!("{above}.is_some()")) {
            out.push(format!("{}.is_some()", whole(above)));
        } else {
            out.push(format!("{}.is_ok()", whole(above)));
        }
    }
    out
}

/// Whether only the engine knows the word `name`, and no fact can write it.
pub fn hidden(system: &System<'_>, name: &str) -> bool {
    ghostly(name) && !system.world.counted.iter().any(|k| k.word == name)
}

pub fn global(system: &System<'_>, name: &str) -> String {
    if let Some(kept) = system.world.counted.iter().find(|k| k.word == name) {
        return kept.text.clone();
    }
    match name.strip_suffix(" is locked") {
        Some(lock) => format!("locked({lock})"),
        None => name.to_owned(),
    }
}

pub fn local(who: &str, name: &str) -> String {
    match name.strip_prefix("__added_") {
        Some(word) => format!("{who}.added({word})"),
        None => format!("{who}.{name}"),
    }
}

/// The value of a word as the source writes it.
pub fn number(shape: Shape, value: u64) -> String {
    match shape {
        Shape::Bool => (value == 1).to_string(),
        Shape::Int(w, true) => signed(w, value).to_string(),
        Shape::Int(..) => value.to_string(),
    }
}

/// `body` for every choice of the processes that `sets` lists by role.
pub fn quantified(system: &System<'_>, names: &Names, sets: &[Option<usize>], body: String) -> String {
    let mut body = body;
    let mut apart = Vec::new();
    for (j, set) in sets.iter().enumerate() {
        for (k, other) in sets.iter().enumerate().take(j) {
            if set.is_some() && set == other {
                apart.push(format!("{} == {}", names.role(k), names.role(j)));
            }
        }
    }
    if !apart.is_empty() {
        body = format!("{} || {body}", apart.join(" || "));
    }
    for (role, set) in sets.iter().enumerate().rev() {
        if let Some(domain) = set.and_then(|s| system.world.procs[s].domain.as_ref()) {
            body = format!("forall {} in {domain} {{ {body} }}", names.role(role));
        }
    }
    body
}

/// `body` wherever every one of `when` holds.
pub fn under(when: &[String], body: Option<&str>) -> String {
    match (when, body) {
        ([], Some(body)) => body.to_owned(),
        ([], None) => "false".to_owned(),
        ([one], _) if !one.contains(" < ") => {
            let not = one.strip_prefix('!').map_or_else(|| format!("!{one}"), str::to_owned);
            body.map_or_else(|| not.clone(), |b| format!("{not} || {b}"))
        }
        (all, body) => {
            let not = format!("!({})", all.join(" && "));
            body.map_or_else(|| not.clone(), |b| format!("{not} || {b}"))
        }
    }
}

struct Writer<'w, 'a> {
    terms: &'w Terms,
    system: &'w System<'a>,
    names: &'w Names,
    view: View,
    fact: &'w Fact,
    picked: Vec<usize>,
    when: Vec<String>,
}

impl Writer<'_, '_> {
    /// The shape of a word that has one of its own.
    fn shape(&self, w: &Word) -> Option<Shape> {
        match w {
            Word::Global(name) => self.view.globals.get(name).map(|l| l.1),
            Word::Local(role, name) => self.view.slots[self.picked[*role]].locals.get(name).map(|l| l.1),
            Word::Cell(_) => Some(Shape::Int(64, false)),
            Word::At(array, _) => self.view.arrays.get(array).map(|row| row.shape),
            Word::Number(_) => None,
            Word::Param(name) => {
                let (_, t, _) = self.system.params.iter().find(|p| p.0 == *name)?;
                Some(Shape::Int(self.terms.width(*t), false))
            }
            Word::Op(_, a, b) => self.shape(a).or_else(|| self.shape(b)),
            Word::Part(_) | Word::Copies | Word::Taken | Word::Wide(..) | Word::Sum(..) | Word::Sized(..) | Word::Fixed(_) => None,
        }
    }

    /// The text of `w`, whose neighbour in the fact has the shape `beside`.
    fn word(&mut self, w: &Word, beside: Option<Shape>) -> Option<String> {
        let system = self.system;
        Some(match w {
            Word::Global(name) => {
                self.when.extend(guards(name, str::to_owned, |n| self.view.globals.contains_key(n)));
                global(self.system, name)
            }
            Word::Local(role, name) => {
                let slot = self.picked[*role];
                let locals = &self.view.slots[slot].locals;
                let (t, shape) = *locals.get(name)?;
                if t == system.state.slots[slot].index {
                    let of = &system.world.procs[system.state.slots[slot].set];
                    return if of.symbolic || self.names.general && of.domain.is_some() { Some(self.names.role(*role).to_owned()) } else { self.terms.as_bv(t).map(|v| number(shape, v)) };
                }
                let who = self.names.process(self.terms, system, slot, *role);
                self.when.extend(guards(name, |n| local(&who, n), |n| locals.contains_key(n)));
                local(&who, name)
            }
            Word::Cell(k) => self.names.role(self.picked.len() + k).to_owned(),
            Word::At(array, index) => {
                let at = self.word(index, Some(Shape::Int(64, false)))?;
                let (base, rest) = array.split_once("[]")?;
                if !matches!(**index, Word::Cell(k) if self.fact.cells.get(k) == Some(array)) {
                    self.when.push(format!("{at} < {base}.len()"));
                }
                format!("{base}[{at}]{rest}")
            }
            Word::Number(n) => number(beside?, *n),
            Word::Param(name) => name.clone(),
            Word::Part(_) | Word::Copies | Word::Taken | Word::Wide(..) | Word::Sum(..) | Word::Sized(..) | Word::Fixed(_) => return None,
            Word::Op(op, a, b) => {
                let (x, y) = self.pair(a, b, beside)?;
                let x = if matches!(**a, Word::Op(Arith::Rem, ..)) { format!("({x})") } else { x };
                match op {
                    Arith::Plus => format!("{x}.wrapping_add({y})"),
                    Arith::Rem => format!("{x} % {}", if matches!(**b, Word::Op(..)) { format!("({y})") } else { y }),
                }
            }
        })
    }

    fn pair(&mut self, a: &Word, b: &Word, beside: Option<Shape>) -> Option<(String, String)> {
        let shape = self.shape(a).or_else(|| self.shape(b)).or(beside);
        Some((self.word(a, shape)?, self.word(b, shape)?))
    }
}

fn order(op: Order) -> &'static str {
    match op {
        Order::Eq => "==",
        Order::Ne => "!=",
        Order::Le => "<=",
        Order::Ge => ">=",
        Order::Lt => "<",
        Order::Gt => ">",
    }
}

/// The source text of `fact`, or nothing if no expression says it. A process that the fact names
/// without reading it is left out, since the text would then say nothing where no such process exists.
pub fn fact(terms: &Terms, system: &System<'_>, names: &Names, fact: &Fact) -> Option<String> {
    if fact.said.is_some() {
        return None;
    }
    let picked = choices(system, &fact.who).into_iter().next()?;
    let read: Vec<bool> = (0..fact.who.len()).map(|role| fact.any.iter().any(|a| a.reads(role))).collect();
    let sets = fact.who.iter().zip(read).map(|(w, read)| match w {
        Who::Any(set) if read => Some(*set),
        Who::Slot(k) if read && names.general => Some(system.state.slots[*k].set).filter(|set| system.world.procs[*set].domain.is_some()),
        _ => None,
    });
    let sets: Vec<Option<usize>> = sets.collect();
    let mut w = Writer { terms, system, names, view: view(terms, &system.state), fact, picked, when: Vec::new() };
    let mut any = Vec::new();
    for atom in &fact.any {
        match atom {
            Atom::Here(role, at, here) => {
                let slot = w.picked[*role];
                let place = standing(&system.world.procs[system.state.slots[slot].set], &names.process(terms, system, slot, *role), *at);
                if *here { any.push(place) } else { w.when.push(place) }
            }
            Atom::Is(word, wanted) => {
                let text = w.word(word, None)?;
                any.push(if *wanted { text } else { format!("!{text}") });
            }
            Atom::Compare(op, a, b) => {
                let (x, y) = w.pair(a, b, None)?;
                let constant = matches!(a, Word::Number(_)) && !matches!(b, Word::Number(_));
                any.push(if constant { format!("{y} {} {x}", order(op.mirrored())) } else { format!("{x} {} {y}", order(*op)) });
            }
            Atom::Total(name) => any.push(format!("{name} == total({name})")),
            Atom::Cover(cover) => {
                let slot = system.state.slots.iter().position(|s| s.set == cover.set)?;
                let (from, to) = (w.word(&cover.from, Some(LONG))?, w.word(&cover.to, Some(LONG))?);
                let shape = &system.world.procs[cover.set];
                let who = format!("{}[{}]", shape.name, names.role(1));
                let away: String = cover.away.iter().map(|at| format!("!{} && ", standing(&system.world.procs[cover.set], &who, *at))).collect();
                let held = local(&who, &cover.local);
                let (number, member, domain) = (names.role(0), names.role(1), shape.domain.as_ref()?);
                w.view.slots[slot].locals.get(&cover.local)?;
                any.push(format!("forall {number} in {from}..{to} {{ exists {member} in {domain} {{ {away}{held} == {number} }} }}"));
            }
        }
    }
    let mut when = std::mem::take(&mut w.when);
    let mut met = BTreeSet::new();
    when.retain(|c| met.insert(c.clone()));
    let body = (!any.is_empty()).then(|| any.join(" || "));
    let mut out = quantified(system, names, &sets, under(&when, body.as_deref()));
    for (k, array) in fact.cells.iter().enumerate().rev() {
        let base = array.split_once("[]")?.0;
        out = format!("forall {} in 0..{base}.len() {{ {out} }}", names.role(fact.who.len() + k));
    }
    Some(out)
}
