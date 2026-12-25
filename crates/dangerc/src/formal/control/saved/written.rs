//! Writes the engine's facts and states in the syntax that [`super::super::eval::Eval`] reads back.

use std::collections::BTreeSet;

use super::super::infer::{view, Atom, Guess, Ref, Shape, View, Who};
use super::super::steps::System;
use super::super::term::{signed, Terms, T};

/// Names for the processes that a fact quantifies over.
#[derive(Default)]
pub struct Names {
    roles: Vec<String>,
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
        Names { roles }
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
            (Some(_), Some(n)) if !shape.symbolic => format!("{}[{n}]", shape.name),
            _ => format!("{}[{}]", shape.name, self.role(role)),
        }
    }
}

pub fn text_of(literal: &str) -> String {
    format!("\"{}\"", literal.replace('\\', "\\\\").replace('"', "\\\""))
}

/// `who` standing at position `at` of the set `set`.
pub fn standing(system: &System<'_>, set: usize, who: &str, at: u64) -> String {
    let shape = &system.world.procs[set];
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

pub fn global(name: &str) -> String {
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
    terms: &'w mut Terms,
    system: &'w System<'a>,
    names: &'w Names,
    view: View,
    picked: Vec<usize>,
    when: Vec<String>,
}

impl Writer<'_, '_> {
    fn constant(&self, t: T, shape: Shape) -> Option<String> {
        if let Some((name, _, _)) = self.system.params.iter().find(|(_, p, _)| *p == t) {
            return Some(name.clone());
        }
        self.terms.as_bv(t).map(|v| number(shape, v))
    }

    /// The text of `r` and the shape of its value.
    fn name(&mut self, r: &Ref) -> Option<(String, Shape)> {
        let system = self.system;
        match r {
            Ref::Global(name) => {
                let shape = self.view.globals.get(name)?.1;
                self.when.extend(guards(name, str::to_owned, |n| self.view.globals.contains_key(n)));
                Some((global(name), shape))
            }
            Ref::Local(role, name) => {
                let slot = self.picked[*role];
                let locals = &self.view.slots[slot].2;
                let (t, shape) = *locals.get(name)?;
                if t == system.state.slots[slot].index {
                    let shape_of = &system.world.procs[system.state.slots[slot].set];
                    let text = if shape_of.symbolic { self.names.role(*role).to_owned() } else { self.constant(t, shape)? };
                    return Some((text, shape));
                }
                let who = self.names.process(self.terms, system, slot, *role);
                self.when.extend(guards(name, |n| local(&who, n), |n| locals.contains_key(n)));
                Some((local(&who, name), shape))
            }
            Ref::Fixed(t) => {
                let shape = Shape::Int(self.terms.width(*t), false);
                Some((self.constant(*t, shape)?, shape))
            }
            Ref::At(array, index) => {
                let (index, _) = self.name(index)?;
                let shape = self.view.arrays.get(array)?.1;
                self.when.push(format!("{index} < {array}.len()"));
                Some((format!("{array}[{index}]"), shape))
            }
        }
    }

    /// The operand of an unsigned comparison, which is how the engine orders every word.
    fn operand(&mut self, r: &Ref, orders: bool) -> Option<String> {
        let (text, shape) = self.name(r)?;
        Some(match shape {
            Shape::Int(w, true) if orders => format!("({text} as u{w})"),
            _ => text,
        })
    }
}

/// The source text of `guess`, or nothing if no expression says it.
pub fn guess(terms: &mut Terms, system: &System<'_>, names: &Names, guess: &Guess) -> Option<String> {
    let mut picked: Vec<usize> = Vec::new();
    for who in &guess.who {
        picked.push(match who {
            Who::Slot(k) => *k,
            Who::Any(set) => (0..system.state.slots.len()).find(|k| system.state.slots[*k].set == *set && !picked.contains(k))?,
        });
    }
    let sets: Vec<Option<usize>> = guess.who.iter().map(|w| if let Who::Any(set) = w { Some(*set) } else { None }).collect();
    let state = view(terms, &system.state);
    let mut w = Writer { terms, system, names, view: state, picked: picked.clone(), when: Vec::new() };
    for (role, at) in guess.at.iter().enumerate() {
        if let Some(at) = at {
            let slot = picked[role];
            let who = names.process(w.terms, system, slot, role);
            w.when.push(standing(system, system.state.slots[slot].set, &who, *at));
        }
    }
    let body = match &guess.atom {
        Atom::Never => None,
        Atom::Is(r, wanted) => {
            let (text, _) = w.name(r)?;
            Some(if *wanted { text } else { format!("!{text}") })
        }
        Atom::Compare(op, a, b) => {
            let orders = !matches!(*op, "==" | "!=");
            let (x, y) = (w.operand(a, orders)?, w.operand(b, orders)?);
            Some(format!("{x} {op} {y}"))
        }
        Atom::Gap(op, a, b, bound) => {
            let (x, y, p) = (w.operand(a, true)?, w.operand(b, true)?, w.operand(&Ref::Fixed(*bound), true)?);
            Some(format!("{x}.wrapping_sub({y}) {op} {p}"))
        }
        Atom::Reach(op, a, b, bound) => {
            let (x, y, p) = (w.operand(a, true)?, w.operand(b, true)?, w.operand(&Ref::Fixed(*bound), true)?);
            Some(format!("{x} {op} {y}.wrapping_add({p})"))
        }
        Atom::Total(name) => Some(format!("{name} == total({name})")),
    };
    let when = std::mem::take(&mut w.when);
    Some(quantified(system, names, &sets, under(&when, body.as_deref())))
}
