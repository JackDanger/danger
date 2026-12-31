//! Writes the engine's facts and states in the syntax that [`super::super::eval::Eval`] reads back.

use std::collections::BTreeSet;

use super::super::eval::{ProcShape, Val};
use super::super::facts::{choices, view, Arith, Atom, End, Fact, Order, Said, Shape, View, Who, Word, OWN};
use super::super::mail::{readings, scalars, words, Seen, Side, BEHIND, HEADER};
use super::super::steps::witness::ghostly;
use super::super::steps::System;
use super::super::term::{signed, Scalar, Terms};

/// What follows the name of an enum in the name of the word that numbers its variants.
const VARIANT: &str = " variant";
/// The most names that one fact may need.
const NAMES: usize = 40;
/// The first of them that stands for a part of a message.
const PARTS: usize = 3;

/// Names for the processes and the array cell that a fact quantifies over.
#[derive(Clone, Default)]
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
        let roles = letters.chain((0..).map(|n| format!("p{n}"))).filter(|n| !taken.contains(n.as_str())).take(NAMES).collect();
        Names { roles, general: false }
    }

    pub fn role(&self, k: usize) -> &str {
        &self.roles[k]
    }

    /// The array at `path`, which may be a local of the process in `slot`.
    fn array(&self, terms: &Terms, system: &System<'_>, slot: Option<usize>, path: &str) -> String {
        match path.strip_prefix(OWN).zip(slot) {
            Some((own, slot)) => local(&self.process(terms, system, slot, 0), own),
            None => path.to_owned(),
        }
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

/// How many processes of each set stand at each place, as claims that name the counts.
pub fn counts(system: &System<'_>) -> Vec<String> {
    let sets = system.world.procs.iter().filter_map(|p| Some((p, p.domain.as_ref()?)));
    sets.flat_map(|(p, domain)| p.places.iter().map(move |place| format!("({domain}).filter(|i| {}).count() == 0", standing(p, &format!("{}[*i]", p.name), place.at)))).collect()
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

/// Whether `rest`, which goes on from the name of `v`, reads what a variant of an enum holds. A source reads that
/// only in a pattern.
fn buried(v: &Val, rest: &str) -> bool {
    let within = |v: &Val, step: &str| rest.strip_prefix(step).is_some_and(|rest| buried(v, rest));
    match v {
        Val::Enum { .. } => rest.starts_with('.'),
        Val::Struct(_, fields) => fields.iter().any(|(f, v)| within(v, &format!(".{f}"))),
        Val::Array(parts) => parts.iter().enumerate().any(|(k, v)| within(v, &format!("[{k}]"))),
        Val::Tuple(parts) => parts.iter().enumerate().any(|(k, v)| within(v, &format!(".{k}"))),
        Val::Option { inner, .. } => within(inner, ".unwrap()"),
        Val::Result { good, bad, .. } => within(good, ".unwrap()") || within(bad, ".unwrap_err()"),
        _ => false,
    }
}

/// The value of a word as the source writes it.
pub fn number(shape: Shape, value: u64) -> String {
    match shape {
        Shape::Bool => (value == 1).to_string(),
        Shape::Int(w, true) => signed(w, value).to_string(),
        Shape::Int(..) | Shape::MathInt => value.to_string(),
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

/// Whether a process has the word `name` from the network, and not from its own code.
pub fn of_network(name: &str) -> bool {
    let words = Seen::ALL.iter().map(|s| s.word()).chain([BEHIND]);
    words.into_iter().any(|s| name.strip_prefix("__").and_then(|n| n.strip_prefix(s)).is_some_and(|n| n.starts_with('(')))
}

struct Writer<'w, 'a> {
    terms: &'w Terms,
    system: &'w System<'a>,
    names: &'w Names,
    view: View,
    fact: &'w Fact,
    picked: Vec<usize>,
    when: Vec<String>,
    /// The parts of its message that the fact names.
    parts: BTreeSet<usize>,
}

impl Writer<'_, '_> {
    /// The name of the field of a message that holds word `part`, and how to read the word there.
    fn reading(&self, said: &Said, part: usize) -> Option<(usize, String)> {
        let world = &self.system.world;
        let mut at = HEADER;
        for (k, (_, ty)) in world.mail.families[said.family].fields.iter().enumerate() {
            let all = readings(world, self.names.roles.get(PARTS + 2 + k)?, ty);
            if part < at + all.len() {
                return Some((k, all[part - at].clone()?));
            }
            at += all.len();
        }
        None
    }

    /// The name of word `part` of the message, which the pattern then binds.
    fn part(&mut self, part: usize) -> Option<String> {
        let said = self.fact.said.as_ref()?;
        self.parts.insert(part);
        match part {
            0 => Some(self.names.role(PARTS).to_owned()),
            1 => None,
            2 => Some(self.names.role(PARTS + 1).to_owned()),
            _ => Some(self.reading(said, part)?.1),
        }
    }

    /// The message of the fact, with every part that it names. As a pattern it leaves out the rest,
    /// and as a value it has none to leave out.
    fn message(&self, said: &Said, pattern: bool) -> Option<String> {
        let world = &self.system.world;
        let f = &world.mail.families[said.family];
        let mut fields = Vec::new();
        let mut at = HEADER;
        for (k, (name, ty)) in f.fields.iter().enumerate() {
            let next = at + scalars(world, ty)?.len();
            let named = !pattern || (at..next).any(|p| self.parts.contains(&p));
            fields.push((name, named.then(|| self.names.roles.get(PARTS + 2 + k)).flatten()));
            at = next;
        }
        let tuple = fields.first().is_some_and(|(name, _)| name.starts_with(|c: char| c.is_ascii_digit()));
        let mut out = f.path.clone();
        if !out.starts_with(char::is_uppercase) {
            return None;
        }
        if tuple {
            let all: Vec<&str> = fields.iter().map(|(_, bound)| bound.map_or("_", String::as_str)).collect();
            out.push_str(&format!("({})", all.join(", ")));
        } else if !fields.is_empty() {
            let mut all: Vec<String> = fields.iter().filter_map(|(name, bound)| Some(format!("{name}: {}", (*bound)?))).collect();
            if all.len() < fields.len() {
                all.push("..".into());
            }
            out.push_str(&format!(" {{ {} }}", all.join(", ")));
        }
        let end = |set: usize, part: usize| {
            let shape = &world.procs[set];
            let named = shape.domain.is_some() && (!pattern || self.parts.contains(&part));
            if named { format!("{}[{}]", shape.name, self.names.role(PARTS + part / 2)) } else { shape.name.clone() }
        };
        if !pattern || self.parts.contains(&2) || matches!(said.end, End::Sender) && !self.picked.is_empty() {
            let [set] = self.sender(said)?[..] else { return None };
            out.push_str(&format!(" from {}", end(set, 2)));
        }
        out.push_str(&format!(" to {}", end(f.to, 0)));
        Some(out)
    }

    /// The sets that the sender of the message may belong to.
    fn sender(&self, said: &Said) -> Option<Vec<usize>> {
        Some(match (said.end, self.picked.first()) {
            (End::Sender, Some(slot)) => vec![self.system.state.slots[*slot].set],
            _ => self.system.world.mail.families[said.family].senders.clone(),
        })
    }

    /// How many messages of a kind there are for the whole program, or for the process that `who` names.
    fn total(&self, name: &str, who: Option<&str>) -> Option<String> {
        let world = &self.system.world;
        let mail = &world.mail;
        if let Some(who) = who {
            for (k, b) in mail.behind.iter().enumerate() {
                let (later, earlier, to) = (&mail.families[b.later].path, &mail.families[b.earlier].path, &world.procs[mail.families[b.later].to].name);
                for (side, ends) in [(Side::Sender, format!("from {who} to {to}")), (Side::Receiver, format!("to {who}"))] {
                    if mail.line_beside(world, k, side) == name {
                        return Some(format!("{BEHIND}({later}, {earlier} {ends})"));
                    }
                }
            }
        }
        let k = (0..mail.tracked.len()).find(|k| if who.is_some() { mail.beside(world, *k) == name } else { mail.name(world, *k) == name })?;
        let t = &mail.tracked[k];
        let f = &mail.families[t.family];
        if !f.path.starts_with(char::is_uppercase) {
            return None;
        }
        let to = &world.procs[f.to].name;
        let ends = match (t.keep.as_slice(), who) {
            ([], None) => format!("to {to}"),
            ([0], Some(who)) => format!("to {who}"),
            ([1, 2], Some(who)) => format!("from {who} to {to}"),
            _ => return None,
        };
        Some(format!("{}({} {ends})", t.seen.word(), f.path))
    }

    /// The shape of a word that has one of its own.
    fn shape(&self, w: &Word) -> Option<Shape> {
        match w {
            Word::Global(name) => self.view.globals.get(name).map(|l| l.1),
            Word::Local(_, name) if of_network(name) => Some(if name.starts_with("__waiting(") { Shape::Int(64, false) } else { Shape::Bool }),
            Word::Local(role, name) => self.view.slots[self.picked[*role]].locals.get(name).map(|l| l.1),
            Word::Cell(_) => Some(Shape::Int(64, false)),
            Word::At(array, _) => self.view.row(array, self.picked.first().copied()).map(|row| row.shape),
            Word::Number(_) => None,
            Word::Part(k) => {
                let world = &self.system.world;
                Some(match *words(world, &world.mail.families[self.fact.said.as_ref()?.family]).get(*k)? {
                    (Scalar::Bool, _) => Shape::Bool,
                    (Scalar::Bv(w), signed) => Shape::Int(w, signed),
                    (Scalar::Int, _) => Shape::MathInt,
                })
            }
            Word::Copies => Some(Shape::Int(64, false)),
            Word::Wide(_, width) | Word::Sized(_, width) => Some(Shape::Int(*width, false)),
            Word::AsInt(_) => Some(Shape::MathInt),
            Word::Sum(more, less) => more.iter().chain(less).find_map(|w| self.shape(w)),
            Word::Taken => Some(Shape::Bool),
            Word::Param(name) => {
                let (_, t, _) = self.system.params.iter().find(|p| p.0 == *name)?;
                Some(Shape::Int(self.terms.width(*t), false))
            }
            Word::Op(_, a, b) => self.shape(a).or_else(|| self.shape(b)),
            Word::Fixed(_) => None,
        }
    }

    /// Whether the source can read the word `name` of the process in `slot`, or of all.
    fn is_readable(&self, slot: Option<usize>, name: &str) -> bool {
        let state = &self.system.state;
        let of = |known: Option<&Val>, first: &str| known.is_some_and(|v| buried(v, &name[first.len()..]));
        let first = name.split(['.', '[', ' ']).next().unwrap_or(name);
        !of(slot.map_or_else(|| state.globals.get(first), |slot| state.slots[slot].locals.get(first)), first)
    }

    /// The text of `w`, whose neighbour in the fact has the shape `beside`.
    fn word(&mut self, w: &Word, beside: Option<Shape>) -> Option<String> {
        let system = self.system;
        Some(match w {
            Word::Global(name) if of_network(&format!("__{name}")) => self.total(name, None)?,
            Word::Global(name) if !self.is_readable(None, name) => return None,
            Word::Global(name) => {
                self.when.extend(guards(name, str::to_owned, |n| self.view.globals.contains_key(n)));
                global(self.system, name)
            }
            Word::Local(role, name) => {
                let slot = self.picked[*role];
                if of_network(name) {
                    return self.total(name, Some(&self.names.process(self.terms, system, slot, *role)));
                }
                if !self.is_readable(Some(slot), name) {
                    return None;
                }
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
                let base = &self.names.array(self.terms, system, self.picked.first().copied(), base);
                if !matches!(**index, Word::Cell(k) if self.fact.cells.get(k) == Some(array)) {
                    self.when.push(format!("{at} < {base}.len()"));
                }
                match base.strip_suffix(" is locked") {
                    Some(lock) => format!("locked({lock}[{at}])"),
                    None => format!("{base}[{at}]{rest}"),
                }
            }
            Word::Number(n) => number(beside?, *n),
            Word::Param(name) => name.clone(),
            Word::Part(k) => self.part(*k)?,
            Word::Copies | Word::Taken => {
                let said = self.fact.said.as_ref()?;
                let all = words(&system.world, &system.world.mail.families[said.family]).len();
                self.parts.extend((0..all).filter(|k| *k != 1));
                let seen = if *w == Word::Copies { Seen::Waiting } else { Seen::Received };
                format!("{}({})", seen.word(), self.message(said, false)?)
            }
            Word::Wide(w, width) | Word::Sized(w, width) => format!("({} as u{width})", self.word(w, None)?),
            Word::AsInt(w) => format!("({} as Int)", self.word(w, None)?),
            Word::Sum(more, less) => {
                let math_int = more.iter().chain(less).find_map(|x| self.shape(x)) == Some(Shape::MathInt);
                if math_int {
                    let mut fmt_term = |w: &Word| -> Option<String> {
                        let s = self.word(w, Some(Shape::MathInt))?;
                        Some(if matches!(w, Word::Op(..) | Word::Sum(..)) { format!("({s})") } else { s })
                    };
                    let mut out = if let Some((first, rest)) = more.split_first() {
                        let mut acc = fmt_term(first)?;
                        for w in rest {
                            acc = format!("{acc} + {}", fmt_term(w)?);
                        }
                        acc
                    } else {
                        "0".to_owned()
                    };
                    for w in less {
                        out = format!("{out} - {}", fmt_term(w)?);
                    }
                    out
                } else {
                    let (first, rest) = more.split_first()?;
                    let mut out = self.word(first, None)?;
                    for (op, w) in rest.iter().map(|w| ("add", w)).chain(less.iter().map(|w| ("sub", w))) {
                        out = format!("{out}.wrapping_{op}({})", self.word(w, None)?);
                    }
                    out
                }
            }
            Word::Fixed(_) => return None,
            Word::Op(op, a, b) => {
                let (x, y) = self.pair(a, b, beside)?;
                let math_int = self.shape(a).or_else(|| self.shape(b)).or(beside) == Some(Shape::MathInt);
                if math_int {
                    let x = if matches!(**a, Word::Op(..) | Word::Sum(..)) { format!("({x})") } else { x };
                    let y = if matches!(**b, Word::Op(..) | Word::Sum(..)) { format!("({y})") } else { y };
                    let sign = match op {
                        Arith::Plus => "+",
                        Arith::Times => "*",
                        Arith::Minus => "-",
                        Arith::Rem => "%",
                        Arith::Over => "/",
                    };
                    format!("{x} {sign} {y}")
                } else {
                    let x = if matches!(**a, Word::Op(Arith::Rem | Arith::Over, ..)) { format!("({x})") } else { x };
                    match op {
                        Arith::Plus => format!("{x}.wrapping_add({y})"),
                        Arith::Times => format!("{x}.wrapping_mul({y})"),
                        Arith::Minus => format!("{x}.wrapping_sub({y})"),
                        Arith::Rem | Arith::Over => {
                            let sign = if *op == Arith::Rem { "%" } else { "/" };
                            format!("{x} {sign} {}", if matches!(**b, Word::Op(..)) { format!("({y})") } else { y })
                        }
                    }
                }
            }
        })
    }

    /// That the enum called `name` is its variant numbered `n`, or is not. A variant with fields is what
    /// none of the others is, if those have no fields.
    fn variant(&mut self, of: &Word, name: &str, op: Order, n: u64) -> Option<String> {
        let system = self.system;
        let mut path = name.split('.');
        let first = path.next()?;
        let mut v = match of {
            Word::Local(role, _) => system.state.slots[self.picked[*role]].locals.get(first)?,
            _ => system.state.globals.get(first)?,
        };
        for field in path {
            let Val::Struct(_, fields) = v else { return None };
            v = fields.get(field)?;
        }
        let Val::Enum { name: ty, .. } = v else { return None };
        let all = &system.world.enums[ty];
        let at = usize::try_from(n).ok()?;
        let plain = |(_, (_, fields)): &(usize, &(String, _))| Vec::is_empty(fields);
        let (says, variants) = if plain(&(at, all.get(at)?)) {
            (op, vec![&all[at].0])
        } else {
            let others: Vec<_> = all.iter().enumerate().filter(|(k, _)| *k != at).collect();
            if others.is_empty() || !others.iter().all(plain) {
                return None;
            }
            (if op == Order::Eq { Order::Ne } else { Order::Eq }, others.into_iter().map(|(_, (variant, _))| variant).collect())
        };
        let read = match of {
            Word::Local(role, _) => local(&self.names.process(self.terms, system, self.picked[*role], *role), name),
            _ => global(self.system, name),
        };
        let each: Vec<String> = variants.iter().map(|variant| format!("{read} {} {ty}::{variant}", order(says))).collect();
        match (each.len(), op) {
            (1, _) => each.into_iter().next(),
            (_, Order::Eq) => Some(format!("({})", each.join(" && "))),
            _ => Some(format!("({})", each.join(" || "))),
        }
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

/// What a fact without a source text is about.
pub fn subject(system: &System<'_>, fact: &Fact) -> String {
    let world = &system.world;
    let words = fact.any.iter().flat_map(|a| match a {
        Atom::Is(w, _) => vec![w],
        Atom::Compare(_, a, b) => vec![a, b],
        _ => Vec::new(),
    });
    for name in words.filter_map(|w| if let Word::Local(_, n) | Word::Global(n) = w { Some(n) } else { None }) {
        let k = (0..world.mail.tracked.len()).find(|k| world.mail.beside(world, *k) == *name || world.mail.name(world, *k) == *name);
        if let Some(t) = k.map(|k| &world.mail.tracked[k]) {
            let f = &world.mail.families[t.family];
            return format!("how many `{}` the network holds for some processes only", f.path);
        }
        if let Some(of) = name.strip_suffix(VARIANT) {
            return format!("which variant `{of}` is, where a variant has fields");
        }
    }
    "a relation that no predicate states".into()
}

/// The source text of `fact`, or nothing if no expression says it. A process that the fact names
/// without reading it is left out, since the text would then say nothing where no such process exists.
pub fn fact(terms: &Terms, system: &System<'_>, names: &Names, fact: &Fact) -> Option<String> {
    texts(terms, system, names, fact).map(|t| t.0)
}

/// That the array cells which `fact` reads are there, wherever it reads them. The text of the fact
/// says nothing where they are not, while the engine reads some cell for every index.
pub fn ranges(terms: &Terms, system: &System<'_>, names: &Names, fact: &Fact) -> Option<String> {
    texts(terms, system, names, fact)?.1
}

fn texts(terms: &Terms, system: &System<'_>, names: &Names, fact: &Fact) -> Option<(String, Option<String>)> {
    let picked = choices(system, &fact.who).into_iter().next()?;
    let read: Vec<bool> = (0..fact.who.len()).map(|role| fact.said.is_some() || fact.any.iter().any(|a| a.reads(role))).collect();
    let sets = fact.who.iter().zip(read).map(|(w, read)| match w {
        Who::Any(set) if read => Some(*set),
        Who::Slot(k) if read && names.general => Some(system.state.slots[*k].set).filter(|set| system.world.procs[*set].domain.is_some()),
        _ => None,
    });
    let sets: Vec<Option<usize>> = sets.collect();
    let mut w = Writer { terms, system, names, view: view(terms, &system.state), fact, picked, when: Vec::new(), parts: BTreeSet::new() };
    let mut any = Vec::new();
    for atom in &fact.any {
        match atom {
            Atom::Here(role, at, here) => {
                let slot = w.picked[*role];
                let place = standing(&system.world.procs[system.state.slots[slot].set], &names.process(terms, system, slot, *role), *at);
                if *here { any.push(place) } else { w.when.push(place) }
            }
            Atom::Is(Word::Local(_, name), true) if super::super::mail::orders(name) => return None,
            Atom::Is(word, wanted) => {
                let text = w.word(word, None)?;
                any.push(if *wanted { text } else { format!("!{text}") });
            }
            Atom::Compare(op @ (Order::Eq | Order::Ne), of @ (Word::Global(name) | Word::Local(_, name)), Word::Number(n)) if name.ends_with(VARIANT) => {
                any.push(w.variant(of, name.strip_suffix(VARIANT)?, *op, *n)?);
            }
            Atom::Compare(op, a, b) => {
                let (x, y) = w.pair(a, b, None)?;
                let constant = matches!(a, Word::Number(_)) && !matches!(b, Word::Number(_));
                any.push(if constant { format!("{y} {} {x}", order(op.mirrored())) } else { format!("{x} {} {y}", order(*op)) });
            }
            Atom::Total(name) => any.push(format!("{name} == total({name})")),
            Atom::Cover(cover) => {
                let kind = cover.shape(system, &w.view)?;
                let (from, to) = (w.word(&cover.from, Some(kind))?, w.word(&cover.to, Some(kind))?);
                let shape = &system.world.procs[cover.set];
                let who = format!("{}[{}]", shape.name, names.role(1));
                let away: String = cover.away.iter().map(|at| format!("!{} && ", standing(&system.world.procs[cover.set], &who, *at))).collect();
                let held = local(&who, &cover.local);
                let (number, member, domain) = (names.role(0), names.role(1), shape.domain.as_ref()?);
                any.push(format!("forall {number} in {from}..{to} {{ exists {member} in {domain} {{ {away}{held} == {number} }} }}"));
            }
        }
    }
    if let Some(said) = &fact.said {
        if let Some((part, wanted)) = said.flag {
            let flag = w.part(part)?;
            w.when.push(if wanted { flag } else { format!("!{flag}") });
        }
        if let Some(slot) = w.picked.first().copied() {
            let part = if matches!(said.end, End::Receiver) { 0 } else { 2 };
            let shape = &system.world.procs[system.state.slots[slot].set];
            if shape.domain.is_some() {
                let index = match terms.as_bv(system.state.slots[slot].index) {
                    Some(n) if !shape.symbolic && !names.general => n.to_string(),
                    _ => names.role(0).to_owned(),
                };
                let name = w.part(part)?;
                any.insert(0, format!("{name} != {index}"));
            }
        }
    }
    let mut when = std::mem::take(&mut w.when);
    let mut met = BTreeSet::new();
    when.retain(|c| met.insert(c.clone()));
    let body = (!any.is_empty()).then(|| any.join(" || "));
    let inside: Vec<String> = when.iter().filter(|c| c.ends_with(".len()")).cloned().collect();
    let ranges = (!inside.is_empty() && fact.said.is_none() && fact.cells.is_empty()).then(|| {
        let rest: Vec<String> = when.iter().filter(|c| !inside.contains(c)).cloned().collect();
        quantified(system, names, &sets, under(&rest, Some(&inside.join(" && "))))
    });
    let mut body = under(&when, body.as_deref());
    if let Some(said) = &fact.said {
        body = format!("forall {} in {} {{ {body} }}", w.message(said, true)?, said.seen.word());
    }
    let (own, shared): (Vec<_>, Vec<_>) = fact.cells.iter().enumerate().partition(|(_, array)| array.starts_with(OWN));
    let over = |mut out: String, arrays: Vec<(usize, &String)>| {
        for (k, array) in arrays.into_iter().rev() {
            let base = names.array(terms, system, w.picked.first().copied(), array.split_once("[]")?.0);
            out = format!("forall {} in 0..{base}.len() {{ {out} }}", names.role(fact.who.len() + k));
        }
        Some(out)
    };
    let out = over(quantified(system, names, &sets, over(body, own)?), shared)?;
    super::Fact::parse(&out).is_ok().then_some((out, ranges))
}
