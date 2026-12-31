//! Helper facts: what the search guesses and the solver certifies.
//!
//! A fact is a clause over every choice of distinct processes and array cells.

use std::collections::BTreeMap;

use super::cover::Cover;
use super::eval::{State, Ty, Val};
use super::mail::{group, Seen, HEADER};
use super::steps::{tally, System};
use super::term::{signed, Set, Terms, T};

/// The processes one name in a fact stands for.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Who {
    Slot(usize),
    /// Any member of the set, other than those that the fact's other names stand for.
    Any(usize),
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Word {
    /// A scalar, or a part of a compound value by its path.
    Global(String),
    Local(usize, String),
    /// The array cell that a quantified name stands for.
    Cell(usize),
    /// An element of the array whose path has `[]` where the index goes. A path that starts with
    /// [`OWN`] is that of a local of the fact's first process.
    At(String, Box<Word>),
    Number(u64),
    Param(String),
    Op(Arith, Box<Word>, Box<Word>),
    /// One word of the message that the fact speaks of.
    Part(usize),
    /// How many copies of that message wait.
    Copies,
    /// Whether some process took that message.
    Taken,
    /// An unsigned word made this many bits long, or a flag as 0 or 1.
    Wide(Box<Word>, u32),
    /// A word lifted to an unbounded mathematical integer.
    AsInt(Box<Word>),
    /// The first words less the second, without a sign.
    Sum(Vec<Word>, Vec<Word>),
    /// At another width, without a sign.
    Sized(Box<Word>, u32),
    /// A value that no step changes.
    Fixed(T),
}

/// The process of a fact that its message comes from or goes to.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum End {
    Sender,
    Receiver,
}

/// The messages that a fact speaks of.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Said {
    pub family: usize,
    pub seen: Seen,
    /// The value of a flag that the message carries.
    pub flag: Option<(usize, bool)>,
    pub end: End,
}

/// How the path of an array begins that is a local of the first process a fact names.
pub const OWN: char = '@';

/// The messages and set elements about which a step is asked, by kind.
pub type Keys = BTreeMap<String, Vec<Vec<T>>>;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Arith {
    Plus,
    Times,
    Minus,
    Rem,
    /// Division without a sign.
    Over,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Order {
    Eq,
    Ne,
    Le,
    Ge,
    Lt,
    Gt,
}

pub const ORDERS: [Order; 6] = [Order::Eq, Order::Ne, Order::Le, Order::Ge, Order::Lt, Order::Gt];

impl Order {
    pub fn negated(self) -> Self {
        match self {
            Order::Eq => Order::Ne,
            Order::Ne => Order::Eq,
            Order::Le => Order::Gt,
            Order::Ge => Order::Lt,
            Order::Lt => Order::Ge,
            Order::Gt => Order::Le,
        }
    }

    /// The same order with its sides exchanged.
    pub fn mirrored(self) -> Self {
        match self {
            Order::Le => Order::Ge,
            Order::Ge => Order::Le,
            Order::Lt => Order::Gt,
            Order::Gt => Order::Lt,
            same => same,
        }
    }

    pub fn holds(self, a: u64, b: u64, shape: Shape) -> bool {
        let order = match shape {
            Shape::Int(w, true) => signed(w, a).cmp(&signed(w, b)),
            _ => a.cmp(&b),
        };
        match self {
            Order::Eq => order.is_eq(),
            Order::Ne => order.is_ne(),
            Order::Le => order.is_le(),
            Order::Ge => order.is_ge(),
            Order::Lt => order.is_lt(),
            Order::Gt => order.is_gt(),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Atom {
    /// The process is at the location, or is not.
    Here(usize, u64, bool),
    Is(Word, bool),
    Compare(Order, Word, Word),
    /// The word is its first value plus what each process added.
    Total(String),
    /// Processes hold every number of a range. As a hypothesis it bounds the length of the range.
    Cover(Cover),
}

impl Word {
    fn renumber(&mut self, role: &[usize]) {
        match self {
            Word::Local(k, _) => *k = role[*k],
            Word::At(_, index) | Word::Wide(index, _) | Word::AsInt(index) => index.renumber(role),
            Word::Op(_, a, b) => {
                a.renumber(role);
                b.renumber(role);
            }
            Word::Sum(more, less) => more.iter_mut().chain(less).for_each(|w| w.renumber(role)),
            Word::Sized(w, _) => w.renumber(role),
            _ => {}
        }
    }
}

impl Word {
    /// Whether `test` holds of the word or of a part of it.
    pub fn any(&self, test: &dyn Fn(&Word) -> bool) -> bool {
        test(self)
            || match self {
                Word::At(_, w) | Word::Wide(w, _) | Word::Sized(w, _) | Word::AsInt(w) => w.any(test),
                Word::Op(_, a, b) => a.any(test) || b.any(test),
                Word::Sum(more, less) => more.iter().chain(less).any(|w| w.any(test)),
                _ => false,
            }
    }

    fn reads(&self, role: usize) -> bool {
        self.any(&|w| match w {
            Word::Local(k, _) => *k == role,
            Word::At(array, _) => role == 0 && array.starts_with(OWN),
            _ => false,
        })
    }
}

impl Atom {
    /// Whether the atom says something of the process in `role`.
    pub fn reads(&self, role: usize) -> bool {
        match self {
            Atom::Here(k, ..) => *k == role,
            Atom::Is(w, _) => w.reads(role),
            Atom::Compare(_, a, b) => a.reads(role) || b.reads(role),
            Atom::Total(_) | Atom::Cover(_) => false,
        }
    }

    fn renumber(&mut self, role: &[usize]) {
        match self {
            Atom::Here(k, ..) => *k = role[*k],
            Atom::Is(w, _) => w.renumber(role),
            Atom::Compare(_, a, b) => {
                a.renumber(role);
                b.renumber(role);
            }
            Atom::Total(_) | Atom::Cover(_) => {}
        }
    }
}

/// At least one atom holds, for every choice of processes and cells, and of messages if it speaks
/// of any.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Fact {
    pub said: Option<Said>,
    pub who: Vec<Who>,
    /// The array that each quantified cell belongs to.
    pub cells: Vec<String>,
    pub any: Vec<Atom>,
}

impl Fact {
    /// The one form of a fact: single processes in order, then the quantified ones as given.
    pub fn new(who: Vec<Who>, cells: Vec<String>, mut any: Vec<Atom>) -> Self {
        let mut order: Vec<usize> = (0..who.len()).collect();
        order.sort_by_key(|k| who[*k]);
        if order.iter().enumerate().any(|(new, old)| new != *old) {
            let mut role = vec![0; who.len()];
            for (new, old) in order.iter().enumerate() {
                role[*old] = new;
            }
            any.iter_mut().for_each(|a| a.renumber(&role));
        }
        let who = order.into_iter().map(|k| who[k]).collect();
        any.sort();
        any.dedup();
        Fact { said: None, who, cells, any }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Shape {
    Bool,
    /// The width, and whether it is signed.
    Int(u32, bool),
    /// Unbounded mathematical integer (`Int`).
    MathInt,
}

pub type Leaves = BTreeMap<String, (T, Shape)>;

#[derive(Clone, Debug)]
pub enum Cells {
    Words { words: T, len: T },
    Parts(Vec<T>),
}

#[derive(Clone, Debug)]
pub struct Row {
    pub cells: Cells,
    pub shape: Shape,
}

impl Row {
    /// The term that holds every element, if one does.
    pub fn whole(&self) -> Option<T> {
        if let Cells::Words { words, .. } = self.cells { Some(words) } else { None }
    }
}

pub struct SlotView {
    pub exists: T,
    pub pc: T,
    pub locals: Leaves,
    /// The arrays that one term holds whole.
    pub arrays: BTreeMap<String, Row>,
}

/// The scalars of a state by path, and its arrays.
pub struct View {
    pub globals: Leaves,
    pub arrays: BTreeMap<String, Row>,
    pub slots: Vec<SlotView>,
    /// The maps, which only the walks read.
    pub maps: BTreeMap<String, T>,
}

impl View {
    /// The array at `path`, for a fact whose first process is in `slot`.
    pub fn row(&self, path: &str, slot: Option<usize>) -> Option<&Row> {
        match path.strip_prefix(OWN) {
            Some(own) => self.slots[slot?].arrays.get(own),
            None => self.arrays.get(path),
        }
    }

    /// The arrays that one term holds whole, by the name of the array itself.
    pub fn whole(&self) -> BTreeMap<&str, (T, Shape)> {
        let words = |row: &Row| if let Cells::Words { words, .. } = row.cells { Some((words, row.shape)) } else { None };
        self.arrays.iter().filter_map(|(path, row)| Some((path.strip_suffix("[]")?, words(row)?))).collect()
    }
}

type Found<'l> = (&'l mut Leaves, &'l mut Vec<(String, Row)>);

fn flatten(name: &str, v: &Val, (out, arrays): Found<'_>) {
    match v {
        Val::Bool(t) => {
            out.insert(name.to_owned(), (*t, Shape::Bool));
        }
        Val::Int { signed, t } => {
            out.insert(name.to_owned(), (*t, Shape::Int(0, *signed)));
        }
        Val::MathInt(t) => {
            out.insert(name.to_owned(), (*t, Shape::MathInt));
        }
        Val::Enum { tag, cases, .. } => {
            out.insert(format!("{name} variant"), (*tag, Shape::Int(0, false)));
            cases.iter().enumerate().for_each(|(k, v)| flatten(&format!("{name}.{k}"), v, (&mut *out, &mut *arrays)));
        }
        Val::Pid { set, index } => {
            out.insert(format!("{name}.set"), (*set, Shape::Int(0, false)));
            out.insert(name.to_owned(), (*index, Shape::Int(0, false)));
        }
        Val::Words { elem, words, len } | Val::Slice { elem, words, len } => {
            if matches!(v, Val::Slice { .. }) {
                out.insert(format!("{name}.len()"), (*len, Shape::Int(64, false)));
            }
            let shape = match elem {
                Ty::Int(w, signed) => Shape::Int(*w, *signed),
                _ => Shape::Bool,
            };
            arrays.push((format!("{name}[]"), Row { cells: Cells::Words { words: *words, len: *len }, shape }));
        }
        Val::Struct(_, fields) => {
            for (f, v) in fields {
                flatten(&format!("{name}.{f}"), v, (out, arrays));
            }
        }
        Val::Array(parts) => {
            for (k, v) in parts.iter().enumerate() {
                flatten(&format!("{name}[{k}]"), v, (out, arrays));
            }
        }
        Val::Tuple(parts) => {
            for (k, v) in parts.iter().enumerate() {
                flatten(&format!("{name}.{k}"), v, (out, arrays));
            }
        }
        Val::Option { some, inner } => {
            out.insert(format!("{name}.is_some()"), (*some, Shape::Bool));
            flatten(&format!("{name}.unwrap()"), inner, (out, arrays));
        }
        Val::Result { ok, good, bad } => {
            out.insert(format!("{name}.is_ok()"), (*ok, Shape::Bool));
            flatten(&format!("{name}.unwrap()"), good, (out, arrays));
            flatten(&format!("{name}.unwrap_err()"), bad, (out, arrays));
        }
        _ => {}
    }
}

fn maps(name: &str, v: &Val, out: &mut BTreeMap<String, T>) {
    match v {
        Val::Map(t) | Val::Set { map: t, .. } => drop(out.insert(name.to_owned(), *t)),
        Val::Struct(_, fields) => fields.iter().for_each(|(f, v)| maps(&format!("{name}.{f}"), v, out)),
        Val::Array(parts) | Val::Tuple(parts) => parts.iter().enumerate().for_each(|(k, v)| maps(&format!("{name}.{k}"), v, out)),
        Val::Option { inner, .. } => maps(name, inner, out),
        _ => {}
    }
}

/// The parts of `state` that plain facts read: its own, and what the network holds of each process.
pub fn watched(terms: &mut Terms, system: &System<'_>, state: &State) -> View {
    let mut out = view(terms, state);
    for (k, slot) in out.slots.iter_mut().enumerate() {
        for (name, t, signed) in system.world.mail.about(&system.world, terms, state, k) {
            let shape = if terms.sort(t) == super::term::BOOL { Shape::Bool } else { Shape::Int(terms.width(t), signed) };
            slot.locals.insert(name, (t, shape));
        }
    }
    out
}

/// The parts of `state` that it holds itself.
pub fn view(terms: &Terms, state: &State) -> View {
    let sized = |terms: &Terms, leaves: &mut Leaves| {
        for (t, shape) in leaves.values_mut() {
            if let Shape::Int(w, _) = shape {
                *w = terms.width(*t);
            }
        }
    };
    let (mut globals, mut found) = (Leaves::new(), Vec::new());
    for (name, v) in &state.globals {
        flatten(name, v, (&mut globals, &mut found));
    }
    sized(terms, &mut globals);
    let mut arrays: BTreeMap<String, Row> = found.into_iter().collect();
    let mut parts: BTreeMap<String, Vec<(usize, T, Shape)>> = BTreeMap::new();
    for (path, (t, shape)) in &globals {
        let Some((base, rest)) = path.split_once('[') else { continue };
        let Some((at, rest)) = rest.split_once(']') else { continue };
        if let Ok(at) = at.parse() {
            parts.entry(format!("{base}[]{rest}")).or_default().push((at, *t, *shape));
        }
    }
    for (path, mut row) in parts {
        row.sort_by_key(|p| p.0);
        let whole = row.iter().enumerate().all(|(k, p)| p.0 == k && p.2 == row[0].2);
        if whole {
            arrays.insert(path, Row { cells: Cells::Parts(row.iter().map(|p| p.1).collect()), shape: row[0].2 });
        }
    }
    let slots = state
        .slots
        .iter()
        .map(|s| {
            let (mut locals, mut found) = (Leaves::new(), Vec::new());
            for (name, v) in &s.locals {
                flatten(name, v, (&mut locals, &mut found));
            }
            sized(terms, &mut locals);
            SlotView { exists: s.exists, pc: s.pc, locals, arrays: found.into_iter().collect() }
        })
        .collect();
    let mut held = BTreeMap::new();
    state.globals.iter().for_each(|(name, v)| maps(name, v, &mut held));
    for (k, slot) in state.slots.iter().enumerate() {
        slot.locals.iter().for_each(|(name, v)| maps(&format!("{k}.{name}"), v, &mut held));
    }
    View { globals, arrays, slots, maps: held }
}

/// The message that a fact is read at, and the state whose network it is in.
#[derive(Clone, Copy)]
pub struct Told<'r> {
    pub state: &'r State,
    pub family: usize,
    pub key: &'r [T],
}

/// The words of `state` whose value one of the states `nexts` leaves out, and those that take theirs
/// from such a word. A run does not know them. What an option without a value holds is not one.
pub fn unknown(terms: &Terms, state: &State, nexts: &[&State]) -> Set {
    let now = view(terms, state);
    let mut out = Set::default();
    let mut takes: Vec<(T, T)> = Vec::new();
    for next in nexts {
        let next = view(terms, next);
        let mut put = |name: &str, var: T, after: Option<T>| match after {
            Some(after) if after != var => takes.push((var, after)),
            None if !name.contains(".unwrap") => drop(out.insert(var)),
            _ => {}
        };
        now.globals.iter().for_each(|(k, l)| put(k, l.0, next.globals.get(k).map(|l| l.0)));
        let whole = next.whole();
        now.whole().iter().for_each(|(k, l)| put(k, l.0, whole.get(k).map(|l| l.0)));
        now.maps.iter().for_each(|(k, t)| put(k, *t, next.maps.get(k).copied()));
        for (a, b) in now.slots.iter().zip(&next.slots) {
            a.locals.iter().for_each(|(k, l)| put(k, l.0, b.locals.get(k).map(|l| l.0)));
            a.arrays.iter().for_each(|(k, row)| row.whole().into_iter().for_each(|t| put(k, t, b.arrays.get(k).and_then(Row::whole))));
        }
    }
    while !out.is_empty() {
        let before = out.len();
        takes.retain(|(var, after)| !(out.contains(var) || reads(terms, *after, &out) && out.insert(*var)));
        if out.len() == before {
            break;
        }
    }
    out
}

/// Whether the value of `t` depends on one of `words`.
pub fn reads(terms: &Terms, t: T, words: &Set) -> bool {
    !words.is_empty() && terms.constants(&[t]).iter().any(|c| words.contains(c))
}

/// Where a fact is read: the processes and the cells its names stand for.
pub struct Reader<'r> {
    pub system: &'r System<'r>,
    pub view: &'r View,
    pub picked: &'r [usize],
    pub cells: &'r [T],
    pub told: Option<Told<'r>>,
}

impl Reader<'_> {
    pub fn word(&self, terms: &mut Terms, w: &Word, wanted: Option<Shape>) -> Option<(T, Shape)> {
        Some(match w {
            Word::Global(name) => *self.view.globals.get(name)?,
            Word::Local(role, name) => *self.view.slots[*self.picked.get(*role)?].locals.get(name)?,
            Word::Cell(k) => (*self.cells.get(*k)?, Shape::Int(64, false)),
            Word::At(array, index) => {
                let index = self.word(terms, index, Some(Shape::Int(64, false)))?.0;
                let row = self.view.row(array, self.picked.first().copied())?;
                let t = match &row.cells {
                    Cells::Words { words, .. } => terms.select(*words, index),
                    Cells::Parts(parts) => {
                        let mut out = *parts.last()?;
                        for (k, part) in parts.iter().enumerate().rev().skip(1) {
                            let k = terms.bv(64, k as u64);
                            let here = terms.eq(index, k);
                            out = terms.ite(here, *part, out);
                        }
                        out
                    }
                };
                (t, row.shape)
            }
            Word::Number(n) => match wanted? {
                Shape::MathInt => (terms.int(i128::from(*n)), Shape::MathInt),
                Shape::Int(w, signed) => {
                    if w < 64 && *n >> w != 0 {
                        return None;
                    }
                    (terms.bv(w, *n), Shape::Int(w, signed))
                }
                Shape::Bool => return None,
            },
            Word::Param(name) => match self.system.world.constants.get(name)? {
                Val::Int { t, signed } => (*t, Shape::Int(terms.width(*t), *signed)),
                _ => return None,
            },
            Word::Part(k) => {
                let t = *self.told?.key.get(*k)?;
                (t, if terms.sort(t) == super::term::BOOL { Shape::Bool } else { Shape::Int(terms.width(t), self.signed(*k)?) })
            }
            Word::Copies => (self.held(terms, Seen::Waiting)?, Shape::Int(64, false)),
            Word::Taken => (self.held(terms, Seen::Received)?, Shape::Bool),
            Word::Wide(w, width) => {
                let (t, shape) = self.word(terms, w, None)?;
                let t = if shape == Shape::Bool {
                    let (one, zero) = (terms.bv(*width, 1), terms.bv(*width, 0));
                    terms.ite(t, one, zero)
                } else {
                    terms.resize(t, *width, false)
                };
                (t, Shape::Int(*width, false))
            }
            Word::AsInt(w) => {
                let (t, shape) = self.word(terms, w, None)?;
                let t = match shape {
                    Shape::MathInt => t,
                    Shape::Int(_, is_signed) => terms.bv_to_int(t, is_signed),
                    Shape::Bool => {
                        let (one, zero) = (terms.int(1), terms.int(0));
                        terms.ite(t, one, zero)
                    }
                };
                (t, Shape::MathInt)
            }
            Word::Op(op, a, b) => {
                let (a, b, shape) = self.pair(terms, a, b, wanted)?;
                if shape == Shape::MathInt {
                    let op = match op {
                        Arith::Plus => "+",
                        Arith::Times => "*",
                        Arith::Minus => "-",
                        Arith::Rem => "mod",
                        Arith::Over => "div",
                    };
                    (terms.int_bin(op, a, b), Shape::MathInt)
                } else {
                    let op = match op {
                        Arith::Plus => "bvadd",
                        Arith::Times => "bvmul",
                        Arith::Minus => "bvsub",
                        Arith::Rem if matches!(shape, Shape::Int(_, true)) => "bvsrem",
                        Arith::Rem => "bvurem",
                        Arith::Over => "bvudiv",
                    };
                    (terms.bin(op, a, b), shape)
                }
            }
            Word::Sum(more, less) => {
                let first_shape = more.iter().chain(less).find_map(|w| self.word(terms, w, None).map(|(_, s)| s)).or(wanted)?;
                if first_shape == Shape::MathInt {
                    let mut sum: Option<T> = None;
                    for w in more {
                        let (t, shape) = self.word(terms, w, Some(Shape::MathInt))?;
                        if shape != Shape::MathInt {
                            return None;
                        }
                        sum = Some(match sum {
                            Some(acc) => terms.int_bin("+", acc, t),
                            None => t,
                        });
                    }
                    let mut sum = sum.unwrap_or_else(|| terms.int(0));
                    for w in less {
                        let (t, shape) = self.word(terms, w, Some(Shape::MathInt))?;
                        if shape != Shape::MathInt {
                            return None;
                        }
                        sum = terms.int_bin("-", sum, t);
                    }
                    (sum, Shape::MathInt)
                } else {
                    let mut sum = None;
                    let mut signed = None;
                    for (op, w) in more.iter().map(|w| ("bvadd", w)).chain(less.iter().map(|w| ("bvsub", w))) {
                        let (t, shape) = self.word(terms, w, Some(first_shape))?;
                        let Shape::Int(width, is_signed) = shape else {
                            return None;
                        };
                        if signed.is_some_and(|s| s != is_signed) {
                            return None;
                        }
                        signed = Some(is_signed);
                        let before = sum.unwrap_or_else(|| terms.bv(width, 0));
                        if terms.width(before) != width {
                            return None;
                        }
                        sum = Some(terms.bin(op, before, t));
                    }
                    let sum = sum?;
                    (sum, Shape::Int(terms.width(sum), signed.unwrap_or(false)))
                }
            }
            Word::Sized(w, width) => {
                let t = self.word(terms, w, None)?.0;
                (terms.resize(t, *width, false), Shape::Int(*width, false))
            }
            Word::Fixed(t) => (*t, Shape::Int(terms.width(*t), false)),
        })
    }

    fn held(&self, terms: &mut Terms, seen: Seen) -> Option<T> {
        let told = self.told?;
        Some(terms.get(self.system.world.mail.map(told.state, seen, told.family), told.key))
    }

    fn signed(&self, part: usize) -> Option<bool> {
        let world = &self.system.world;
        super::mail::words(world, &world.mail.families[self.told?.family]).get(part).map(|w| w.1)
    }

    /// What must be false of the message for the fact to say nothing about it.
    fn unsaid(&self, terms: &mut Terms, said: &Said) -> Option<Vec<T>> {
        let there = self.held(terms, said.seen)?;
        let key = self.told?.key;
        let mut out = vec![if said.seen == Seen::Waiting {
            let zero = terms.bv(64, 0);
            terms.eq(there, zero)
        } else {
            terms.not(there)
        }];
        if let Some((part, wanted)) = said.flag {
            out.push(if wanted { terms.not(key[part]) } else { key[part] });
        }
        for slot in self.picked {
            let slot = &self.system.state.slots[*slot];
            let here = match said.end {
                End::Receiver => terms.eq(key[0], slot.index),
                End::Sender => {
                    let set = terms.bv(8, slot.set as u64);
                    terms.same(&key[1..HEADER], &[set, slot.index])
                }
            };
            out.push(terms.not(here));
        }
        Some(out)
    }

    fn pair(&self, terms: &mut Terms, a: &Word, b: &Word, wanted: Option<Shape>) -> Option<(T, T, Shape)> {
        let first = self.word(terms, a, None);
        let second = self.word(terms, b, first.map(|f| f.1).or(wanted))?;
        let first = match first {
            Some(first) => first,
            None => self.word(terms, a, Some(second.1))?,
        };
        (first.1 == second.1).then_some((first.0, second.0, first.1))
    }

    pub fn atom(&self, terms: &mut Terms, atom: &Atom) -> Option<T> {
        Some(match atom {
            Atom::Here(role, at, here) => {
                let at = terms.bv(16, *at);
                let same = terms.eq(self.view.slots[*self.picked.get(*role)?].pc, at);
                if *here { same } else { terms.not(same) }
            }
            Atom::Is(w, wanted) => {
                let (t, shape) = self.word(terms, w, None)?;
                if shape != Shape::Bool {
                    return None;
                }
                if *wanted { t } else { terms.not(t) }
            }
            Atom::Compare(op, a, b) => {
                let (a, b, shape) = self.pair(terms, a, b, None)?;
                if shape == Shape::MathInt {
                    match op {
                        Order::Eq => terms.eq(a, b),
                        Order::Ne => {
                            let same = terms.eq(a, b);
                            terms.not(same)
                        }
                        Order::Lt => terms.int_cmp("<", a, b),
                        Order::Le => terms.int_cmp("<=", a, b),
                        Order::Gt => terms.int_cmp("<", b, a),
                        Order::Ge => terms.int_cmp("<=", b, a),
                    }
                } else {
                    let (lt, le) = if matches!(shape, Shape::Int(_, true)) { ("bvslt", "bvsle") } else { ("bvult", "bvule") };
                    match op {
                        Order::Eq => terms.eq(a, b),
                        Order::Ne => {
                            let same = terms.eq(a, b);
                            terms.not(same)
                        }
                        Order::Lt => terms.cmp(lt, a, b),
                        Order::Le => terms.cmp(le, a, b),
                        Order::Gt => terms.cmp(lt, b, a),
                        Order::Ge => terms.cmp(le, b, a),
                    }
                }
            }
            Atom::Total(name) => {
                let now = self.view.globals.get(name)?.0;
                let Val::Int { t: mut sum, .. } = self.system.init.globals.get(name)?.clone() else { return None };
                for slot in &self.view.slots {
                    if let Some((added, _)) = slot.locals.get(&tally(name)) {
                        sum = terms.bin("bvadd", sum, *added);
                    }
                }
                terms.eq(now, sum)
            }
            Atom::Cover(cover) => cover.bound(terms, self.system, self.view)?,
        })
    }

    /// What a fact says here: nothing when a process or cell it names does not exist.
    pub fn fact(&self, terms: &mut Terms, fact: &Fact) -> Option<T> {
        let mut any = Vec::with_capacity(fact.any.len() + fact.who.len());
        for atom in &fact.any {
            any.push(self.atom(terms, atom)?);
        }
        for slot in self.picked {
            any.push(terms.not(self.view.slots[*slot].exists));
        }
        if let Some(said) = &fact.said {
            any.extend(self.unsaid(terms, said)?);
        }
        for (cell, array) in self.cells.iter().zip(&fact.cells) {
            let len = match &self.view.row(array, self.picked.first().copied())?.cells {
                Cells::Words { len, .. } => *len,
                Cells::Parts(parts) => terms.bv(64, parts.len() as u64),
            };
            let inside = terms.cmp("bvult", *cell, len);
            any.push(terms.not(inside));
        }
        Some(terms.or(&any))
    }
}

impl Said {
    /// The messages in `keys` that the fact may speak of.
    pub fn among<'k>(&self, keys: &'k Keys) -> &'k [Vec<T>] {
        keys.get(&group(self.family)).map_or(&[], Vec::as_slice)
    }
}

/// Every choice of distinct slots for `who`.
pub fn choices(system: &System<'_>, who: &[Who]) -> Vec<Vec<usize>> {
    let mut out = vec![Vec::new()];
    for w in who {
        let options: Vec<usize> = match w {
            Who::Slot(k) => vec![*k],
            Who::Any(set) => (0..system.state.slots.len()).filter(|k| system.state.slots[*k].set == *set).collect(),
        };
        out = out
            .into_iter()
            .flat_map(|picked: Vec<usize>| {
                options
                    .iter()
                    .filter(|k| !picked.contains(k))
                    .map(|k| picked.iter().copied().chain([*k]).collect())
                    .collect::<Vec<Vec<usize>>>()
            })
            .collect();
    }
    out
}

/// Every choice of `count` cells among `at`.
pub fn cell_choices(count: usize, at: &[T]) -> Vec<Vec<T>> {
    let mut out = vec![Vec::new()];
    for _ in 0..count {
        out = out.iter().flat_map(|c: &Vec<T>| at.iter().map(|t| c.iter().copied().chain([*t]).collect::<Vec<T>>())).collect();
    }
    out
}
