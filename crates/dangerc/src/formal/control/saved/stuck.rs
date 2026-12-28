//! The step that a proof cannot rule out, as the few parts of the state that make it possible.

use std::collections::{BTreeMap, BTreeSet, HashSet};

use super::super::facts::{view, Shape, View};
use super::super::solver::{number, Halt, Meter, Solver, Verdict};
use super::super::steps::witness::ghostly;
use super::super::steps::{System, Transition};
use super::super::term::{Terms, BOOL, T};
use super::written::{global, guards, hidden, local, number as spelled, standing, Names};

/// Pairs of words compared with each other. Beyond it each word is only compared with constants.
const RELATED: usize = 40;
/// Numbers of the program that a word is compared with.
const MENTIONED: usize = 8;

#[derive(Clone)]
pub struct Stuck {
    /// The step, or nothing for an initial state.
    pub step: Option<String>,
    /// Conditions that together let the step break the claim. Empty if only the whole state does.
    pub needs: Vec<String>,
    pub after: Vec<String>,
    pub whole: Vec<String>,
    /// The values of the params in that state.
    pub values: Vec<(String, u64)>,
}

impl Stuck {
    pub fn text(&self) -> String {
        let mut out = Vec::new();
        if let Some(step) = &self.step {
            if self.needs.is_empty() {
                out.push(format!("    stuck at {step}, from the whole state below"));
            } else {
                out.push(format!(
                    "    stuck at {step}, whenever\n        {}",
                    self.needs.join(" && ")
                ));
            }
            if !self.after.is_empty() {
                out.push(format!(
                    "    which leaves\n        {}",
                    self.after.join(" && ")
                ));
            }
        }
        out.push(format!(
            "    one whole state:\n        {}",
            self.whole.join("\n        ")
        ));
        out.join("\n")
    }
}

#[derive(Clone)]
enum Name {
    Param(String),
    Global(String),
    Local(usize, String),
    Index(usize),
    Element(String, u64),
    Held(String, Box<Leaf>),
}

#[derive(Clone)]
struct Leaf {
    name: Name,
    t: T,
    shape: Shape,
}

enum Part {
    Exists(usize),
    At(usize, u64),
    Is(Leaf, u64),
    Not(Leaf, u64),
    Relates(Leaf, &'static str, Leaf),
    Bound(Leaf, &'static str, u64),
}

struct Literal {
    part: Part,
    holds: T,
    /// Parts of a lower rank go first when fewer suffice.
    rank: u8,
}

struct Reader<'r, 'a> {
    system: &'r System<'a>,
    names: &'r Names,
    /// The role of each slot that stands for any member of its set.
    roles: BTreeMap<usize, usize>,
}

impl Reader<'_, '_> {
    fn process(&self, terms: &Terms, slot: usize) -> String {
        self.names.process(
            terms,
            self.system,
            slot,
            self.roles.get(&slot).copied().unwrap_or(0),
        )
    }

    fn name(&self, terms: &Terms, now: &View, name: &Name, when: &mut Vec<String>) -> String {
        match name {
            Name::Param(name) => name.clone(),
            Name::Global(name) => {
                when.extend(guards(name, str::to_owned, |n| now.globals.contains_key(n)));
                global(self.system, name)
            }
            Name::Local(slot, name) => {
                let who = self.process(terms, *slot);
                when.extend(guards(
                    name,
                    |n| local(&who, n),
                    |n| now.slots[*slot].locals.contains_key(n),
                ));
                local(&who, name)
            }
            Name::Index(slot) => self
                .names
                .role(self.roles.get(slot).copied().unwrap_or(0))
                .to_owned(),
            Name::Element(array, n) => {
                when.push(format!("{n} < {array}.len()"));
                format!("{array}[{n}]")
            }
            Name::Held(array, index) => {
                let index = self.name(terms, now, &index.name, when);
                when.push(format!("{index} < {array}.len()"));
                format!("{array}[{index}]")
            }
        }
    }

    fn part(&self, terms: &Terms, now: &View, part: &Part) -> Vec<String> {
        let mut when = Vec::new();
        let text = match part {
            Part::Exists(_) => return when,
            Part::At(slot, at) => standing(
                &self.system.world.procs[self.system.state.slots[*slot].set],
                &self.process(terms, *slot),
                *at,
            ),
            Part::Is(leaf, v) => {
                let name = self.name(terms, now, &leaf.name, &mut when);
                match (leaf.shape, v) {
                    (Shape::Bool, 1) => name,
                    (Shape::Bool, _) => format!("!{name}"),
                    (shape, v) => format!("{name} == {}", spelled(shape, *v)),
                }
            }
            Part::Not(leaf, v) => format!(
                "{} != {}",
                self.name(terms, now, &leaf.name, &mut when),
                spelled(leaf.shape, *v)
            ),
            Part::Bound(leaf, op, v) => format!(
                "{} {op} {}",
                self.name(terms, now, &leaf.name, &mut when),
                spelled(leaf.shape, *v)
            ),
            Part::Relates(a, op, b) => {
                let (x, y) = (
                    self.name(terms, now, &a.name, &mut when),
                    self.name(terms, now, &b.name, &mut when),
                );
                format!("{x} {op} {y}")
            }
        };
        when.push(text);
        when
    }
}

/// Asks for the value of each term in one model of what `z3` holds.
fn model(
    z3: &mut Solver,
    terms: &Terms,
    asked: &[T],
    declared: &mut HashSet<T>,
    meter: &Meter,
) -> Result<Option<Vec<String>>, Halt> {
    let mut text = String::new();
    for t in asked {
        terms.declare(*t, declared, &mut text);
    }
    z3.send(&text)?;
    if z3.check(meter)? != Verdict::Sat {
        return Ok(None);
    }
    z3.values(&asked.iter().map(|t| terms.text(*t)).collect::<Vec<_>>())
        .map(Some)
}

struct Seen<'v> {
    leaves: Vec<(Leaf, u64)>,
    exists: Vec<bool>,
    at: Vec<u64>,
    now: &'v View,
}

fn scalars(system: &System<'_>, now: &View) -> Vec<Leaf> {
    let mut out: Vec<Leaf> = Vec::new();
    for (name, t, _) in &system.params {
        let signed = matches!(
            system.world.constants.get(name),
            Some(super::super::eval::Val::Int { signed: true, .. })
        );
        out.push(Leaf {
            name: Name::Param(name.clone()),
            t: *t,
            shape: Shape::Int(0, signed),
        });
    }
    for (name, (t, shape)) in now.globals.iter().filter(|(n, _)| !hidden(system, n)) {
        out.push(Leaf {
            name: Name::Global(name.clone()),
            t: *t,
            shape: *shape,
        });
    }
    for (k, slot) in now.slots.iter().enumerate() {
        let index = system.state.slots[k].index;
        if system.world.procs[system.state.slots[k].set].symbolic {
            out.push(Leaf {
                name: Name::Index(k),
                t: index,
                shape: Shape::Int(64, false),
            });
        }
        for (name, (t, shape)) in slot
            .locals
            .iter()
            .filter(|(n, l)| l.0 != index && !ghostly(n))
        {
            out.push(Leaf {
                name: Name::Local(k, name.clone()),
                t: *t,
                shape: *shape,
            });
        }
    }
    out
}

/// Whether the options and results above the leaf hold the value it reads.
fn meaningful(leaf: &Leaf, values: &BTreeMap<T, u64>, now: &View) -> bool {
    let (name, leaves) = match &leaf.name {
        Name::Global(name) => (name, &now.globals),
        Name::Local(slot, name) => (name, &now.slots[*slot].locals),
        _ => return true,
    };
    let is = |n: String| {
        leaves
            .get(&n)
            .map(|l| values.get(&l.0).copied().unwrap_or(1) == 1)
    };
    name.match_indices(".unwrap").all(|(at, found)| {
        let above = &name[..at];
        if name[at + found.len()..].starts_with("_err") {
            is(format!("{above}.is_ok()")) != Some(true)
        } else {
            is(format!("{above}.is_some()")).or_else(|| is(format!("{above}.is_ok()")))
                != Some(false)
        }
    })
}

fn whole(reader: &Reader<'_, '_>, terms: &Terms, seen: &Seen<'_>) -> Vec<String> {
    let mut lines = Vec::new();
    let say = |leaf: &Leaf, v: u64| {
        reader
            .part(terms, seen.now, &Part::Is(leaf.clone(), v))
            .pop()
            .unwrap_or_default()
    };
    let of = |slot: Option<usize>| -> Vec<String> {
        let mine = seen.leaves.iter().filter(|(l, _)| match &l.name {
            Name::Local(k, name) => Some(*k) == slot && !name.starts_with("__"),
            Name::Index(k) => Some(*k) == slot,
            Name::Held(..) => false,
            _ => slot.is_none(),
        });
        mine.map(|(l, v)| say(l, *v)).collect()
    };
    let shared = of(None);
    if !shared.is_empty() {
        lines.push(shared.join(" && "));
    }
    for (k, slot) in reader.system.state.slots.iter().enumerate() {
        if seen.exists[k] {
            let mut all = vec![standing(
                &reader.system.world.procs[slot.set],
                &reader.process(terms, k),
                seen.at[k],
            )];
            all.extend(of(Some(k)));
            lines.push(all.join(" && "));
        }
    }
    lines
}

/// Describes the state in which `value` holds, for a state that a run reaches. What it does not know
/// is left out.
pub fn state(
    terms: &Terms,
    system: &System<'_>,
    names: &Names,
    value: &mut dyn FnMut(T) -> Option<u64>,
) -> Vec<String> {
    let now = view(terms, &system.state);
    let mut leaves = scalars(system, &now);
    let values: BTreeMap<T, u64> = leaves
        .iter()
        .filter_map(|l| Some((l.t, value(l.t)?)))
        .collect();
    leaves.retain(|l| values.contains_key(&l.t));
    let reader = Reader {
        system,
        names,
        roles: every_role(system),
    };
    let seen = Seen {
        leaves: leaves
            .into_iter()
            .filter(|l| meaningful(l, &values, &now))
            .map(|l| (l.clone(), values[&l.t]))
            .collect(),
        exists: system
            .state
            .slots
            .iter()
            .map(|s| value(s.exists) == Some(1))
            .collect(),
        at: system
            .state
            .slots
            .iter()
            .map(|s| value(s.pc).unwrap_or(0))
            .collect(),
        now: &now,
    };
    whole(&reader, terms, &seen)
}

/// A role for each slot of a set too large to name its members.
fn every_role(system: &System<'_>) -> BTreeMap<usize, usize> {
    let any = system
        .state
        .slots
        .iter()
        .enumerate()
        .filter(|(_, s)| system.world.procs[s.set].symbolic);
    let mut seen: BTreeMap<usize, usize> = BTreeMap::new();
    any.map(|(k, s)| {
        let nth = seen.entry(s.set).or_default();
        *nth += 1;
        (k, *nth - 1)
    })
    .collect()
}

fn constant(terms: &mut Terms, t: T, value: u64) -> T {
    if terms.sort(t) == BOOL {
        return terms.bool(value == 1);
    }
    let w = terms.width(t);
    terms.bv(w, value)
}

/// What is true of the state `seen`, from the least telling to the most. `numbers` are the ones
/// that the step and the claim mention.
fn literals(
    terms: &mut Terms,
    system: &System<'_>,
    seen: &Seen<'_>,
    mover: usize,
    numbers: &BTreeSet<(u32, u64)>,
) -> Vec<Literal> {
    let mut out = Vec::new();
    let mut put = |terms: &Terms, part: Part, holds: T, rank: u8| {
        if terms.as_bool(holds).is_none() {
            out.push(Literal { part, holds, rank });
        }
    };
    for (k, slot) in system
        .state
        .slots
        .iter()
        .enumerate()
        .filter(|(k, _)| seen.exists[*k])
    {
        put(terms, Part::Exists(k), slot.exists, 9);
        let at = terms.bv(16, seen.at[k]);
        let here = terms.eq(slot.pc, at);
        put(
            terms,
            Part::At(k, seen.at[k]),
            here,
            if k == mover { 8 } else { 7 },
        );
    }
    let of_absent =
        |l: &Leaf| matches!(&l.name, Name::Local(k, _) | Name::Index(k) if !seen.exists[*k]);
    let present: Vec<&(Leaf, u64)> = seen.leaves.iter().filter(|(l, _)| !of_absent(l)).collect();
    for (leaf, v) in &present {
        let value = constant(terms, leaf.t, *v);
        let holds = terms.eq(leaf.t, value);
        let rank = match leaf.shape {
            Shape::Bool => 5,
            _ if matches!(leaf.name, Name::Index(_)) => 0,
            _ => u8::from(*v < 2),
        };
        put(terms, Part::Is(leaf.clone(), *v), holds, rank);
    }
    let words: Vec<&(Leaf, u64)> = present
        .into_iter()
        .filter(|(l, _)| l.shape != Shape::Bool)
        .take(RELATED)
        .collect();
    for (leaf, v) in &words {
        let w = terms.width(leaf.t);
        for (_, n) in numbers
            .iter()
            .filter(|(width, n)| *width == w && n != v)
            .take(MENTIONED)
        {
            let value = terms.bv(w, *n);
            let same = terms.eq(leaf.t, value);
            let apart = terms.not(same);
            put(terms, Part::Not((*leaf).clone(), *n), apart, 3);
        }
        let Shape::Int(_, s) = leaf.shape else {
            continue;
        };
        let place = |n: u64| {
            if s {
                super::super::term::signed(w, n)
            } else {
                n as i64 ^ i64::MIN
            }
        };
        let near = numbers
            .iter()
            .filter(|(width, _)| *width == w)
            .map(|(_, n)| *n);
        let below = near
            .clone()
            .filter(|n| place(*n) < place(*v))
            .max_by_key(|n| place(*n));
        let above = near
            .filter(|n| place(*n) > place(*v))
            .min_by_key(|n| place(*n));
        for (op, n) in [(">", below), ("<", above)] {
            let Some(n) = n else { continue };
            let bound = terms.bv(w, n);
            let (low, high) = if op == ">" {
                (bound, leaf.t)
            } else {
                (leaf.t, bound)
            };
            let holds = terms.cmp(if s { "bvslt" } else { "bvult" }, low, high);
            put(terms, Part::Bound((*leaf).clone(), op, n), holds, 1);
        }
    }
    for (j, (a, x)) in words.iter().enumerate() {
        for (b, y) in &words[j + 1..] {
            let (Shape::Int(_, s), Shape::Int(_, z)) = (a.shape, b.shape) else {
                continue;
            };
            if terms.width(a.t) != terms.width(b.t) || s != z {
                continue;
            }
            let same = terms.eq(a.t, b.t);
            if x == y {
                put(terms, Part::Relates(a.clone(), "==", b.clone()), same, 4);
                continue;
            }
            let w = terms.width(a.t);
            let less = if s {
                super::super::term::signed(w, *x) < super::super::term::signed(w, *y)
            } else {
                x < y
            };
            let (low, high) = if less { (a, b) } else { (b, a) };
            let ordered = terms.cmp(if s { "bvslt" } else { "bvult" }, low.t, high.t);
            put(
                terms,
                Part::Relates(low.clone(), "<", high.clone()),
                ordered,
                2,
            );
            let apart = terms.not(same);
            put(terms, Part::Relates(a.clone(), "!=", b.clone()), apart, 3);
        }
    }
    let others =
        |leaf: &Leaf| matches!(&leaf.name, Name::Local(k, _) | Name::Index(k) if *k != mover);
    out.sort_by_key(|l| {
        let near = match &l.part {
            Part::Relates(a, _, b) => !others(a) && !others(b),
            Part::Is(a, _) | Part::Not(a, _) | Part::Bound(a, ..) => !others(a),
            _ => true,
        };
        (l.rank, near)
    });
    out
}

/// Drops from `all` what `enough` does not need, in order.
pub fn shrink<X>(
    mut all: Vec<X>,
    mut enough: impl FnMut(&[&X]) -> Result<bool, Halt>,
) -> Result<Option<Vec<X>>, Halt> {
    if !enough(&all.iter().collect::<Vec<_>>())? {
        return Ok(None);
    }
    let mut size = all.len().div_ceil(2).max(1);
    loop {
        let mut from = 0;
        while from < all.len() {
            let to = (from + size).min(all.len());
            let rest: Vec<&X> = all[..from].iter().chain(&all[to..]).collect();
            if enough(&rest)? {
                all.drain(from..to);
            } else {
                from = to;
            }
        }
        if size == 1 {
            return Ok(Some(all));
        }
        size = size.div_ceil(2);
    }
}

/// A stuck step, and the values that terms have in it.
pub type Explained = (Stuck, BTreeMap<T, u64>);

/// Explains a model of `hypotheses` in which `step`, taken when `given` holds, breaks `claim`, and
/// gives the values that its terms and those in `also` have there.
#[allow(clippy::too_many_arguments)]
pub fn explain(
    z3: &mut Solver,
    terms: &mut Terms,
    system: &System<'_>,
    names: &Names,
    meter: &Meter,
    hypotheses: &[T],
    (given, also): (&[T], &[T]),
    claim: T,
    step: Option<&Transition>,
) -> Result<Option<Explained>, Halt> {
    let state_now = if step.is_some() {
        &system.state
    } else {
        &system.init
    };
    let now = view(terms, state_now);
    let arrays = now.whole();
    let next = step.map(|s| view(terms, &s.next));
    let mut leaves = scalars(system, &now);
    let mut roots = given.to_vec();
    roots.push(claim);
    let known: BTreeSet<T> = {
        let state = state_now
            .slots
            .iter()
            .flat_map(|s| [s.pc, s.exists, s.index]);
        leaves
            .iter()
            .map(|l| l.t)
            .chain(state)
            .chain(arrays.values().map(|a| a.0))
            .collect()
    };
    let inputs: Vec<T> = terms
        .constants(&roots)
        .into_iter()
        .filter(|t| !known.contains(t))
        .collect();
    let scalar = |t: &T| matches!(terms.sort(*t), super::super::term::Sort::Scalar(_));
    let inputs: Vec<T> = inputs.into_iter().filter(scalar).collect();
    let indexes: Vec<T> = if arrays.is_empty() {
        Vec::new()
    } else {
        terms
            .indexes(&roots)
            .into_iter()
            .filter(|t| terms.width(*t) == 64)
            .collect()
    };

    z3.reset()?;
    let mut declared = HashSet::new();
    let broken = terms.not(claim);
    let mut text = String::new();
    for t in hypotheses.iter().chain([&broken]) {
        terms.declare(*t, &mut declared, &mut text);
        text.push_str(&format!("(assert {})\n", terms.text(*t)));
    }
    z3.send(&text)?;
    let after: Vec<(Leaf, T)> = next
        .as_ref()
        .map_or_else(Vec::new, |next| changed(system, &now, next));
    let mut asked: Vec<T> = leaves.iter().map(|l| l.t).collect();
    asked.extend(state_now.slots.iter().flat_map(|s| [s.exists, s.pc]));
    asked.extend(step.iter().flat_map(|s| s.next.slots.iter().map(|s| s.pc)));
    asked.extend(after.iter().map(|(_, t)| *t));
    asked.extend(inputs.iter().chain(&indexes).chain(also));
    asked.sort_unstable();
    asked.dedup();
    let Some(found) = model(z3, terms, &asked, &mut declared, meter)? else {
        return Ok(None);
    };
    let mut values: BTreeMap<T, u64> = BTreeMap::new();
    for (t, v) in asked.iter().zip(found) {
        let Some(v) = number(&v) else { return Ok(None) };
        values.insert(*t, v);
    }
    let mut elements = Vec::new();
    for (array, (words, shape)) in &arrays {
        let ats: BTreeSet<u64> = indexes.iter().map(|t| values[t]).collect();
        for at in ats {
            let index = terms.bv(64, at);
            elements.push(Leaf {
                name: Name::Element((*array).to_owned(), at),
                t: terms.select(*words, index),
                shape: *shape,
            });
        }
    }
    if !elements.is_empty() {
        let text: Vec<String> = elements.iter().map(|l| terms.inline(l.t)).collect();
        for (leaf, v) in elements.iter().zip(z3.values(&text)?) {
            let Some(v) = number(&v) else { return Ok(None) };
            values.insert(leaf.t, v);
        }
        let held: Vec<(String, Leaf, Shape, u64)> = leaves
            .iter()
            .filter(|l| l.shape == Shape::Int(64, false))
            .flat_map(|index| elements.iter().map(move |e| (index, e)))
            .filter_map(|(index, e)| match &e.name {
                Name::Element(array, at) if *at == values[&index.t] => {
                    Some((array.clone(), index.clone(), e.shape, values[&e.t]))
                }
                _ => None,
            })
            .collect();
        leaves.extend(elements);
        for (array, index, shape, v) in held {
            let t = terms.select(arrays[array.as_str()].0, index.t);
            values.insert(t, v);
            leaves.push(Leaf {
                name: Name::Held(array, Box::new(index)),
                t,
                shape,
            });
        }
    }
    let seen = Seen {
        leaves: leaves
            .iter()
            .filter(|l| meaningful(l, &values, &now))
            .map(|l| (l.clone(), values[&l.t]))
            .collect(),
        exists: state_now
            .slots
            .iter()
            .map(|s| values[&s.exists] == 1)
            .collect(),
        at: state_now.slots.iter().map(|s| values[&s.pc]).collect(),
        now: &now,
    };
    let params = system
        .params
        .iter()
        .map(|(name, t, _)| (name.clone(), values[t]))
        .collect();
    let mut reader = Reader {
        system,
        names,
        roles: every_role(system),
    };
    let Some(step) = step else {
        let whole = whole(&reader, terms, &seen);
        return Ok(Some((
            Stuck {
                step: None,
                needs: Vec::new(),
                after: Vec::new(),
                whole,
                values: params,
            },
            values,
        )));
    };

    let numbers = terms.numbers(&roots);
    let all = literals(terms, system, &seen, step.slot, &numbers);
    z3.reset()?;
    let mut declared = HashSet::new();
    let mut holds = step.when.clone();
    holds.push(broken);
    let breaks = terms.and(&holds);
    let safe = terms.not(breaks);
    let mut fixed: Vec<T> = given
        .iter()
        .copied()
        .filter(|t| !step.when.contains(t))
        .collect();
    fixed.push(safe);
    for t in &inputs {
        let value = constant(terms, *t, values[t]);
        fixed.push(terms.eq(*t, value));
    }
    let mut text = String::new();
    for t in fixed.iter().chain(all.iter().map(|l| &l.holds)) {
        terms.declare(*t, &mut declared, &mut text);
    }
    for t in &fixed {
        text.push_str(&format!("(assert {})\n", terms.text(*t)));
    }
    z3.send(&text)?;
    let needed = shrink(all, |some| {
        let all: String = some
            .iter()
            .map(|l| format!("(assert {})\n", terms.text(l.holds)))
            .collect();
        z3.send(&format!("(push)\n{all}"))?;
        let verdict = z3.check(meter)?;
        z3.send("(pop)\n")?;
        Ok(verdict == Verdict::Unsat)
    })?
    .unwrap_or_default();

    let mut used: BTreeSet<usize> = BTreeSet::new();
    let mut note = |leaf: &Leaf| {
        let mut at = &leaf.name;
        while let Name::Held(_, index) = at {
            at = &index.name;
        }
        if let Name::Local(k, _) | Name::Index(k) = at {
            used.insert(*k);
        }
    };
    let mut standing_at = Vec::new();
    for l in &needed {
        match &l.part {
            Part::Exists(k) | Part::At(k, _) => standing_at.push(*k),
            Part::Is(leaf, _) | Part::Not(leaf, _) | Part::Bound(leaf, ..) => note(leaf),
            Part::Relates(a, _, b) => [a, b].into_iter().for_each(&mut note),
        }
    }
    used.extend(standing_at);
    let any: Vec<usize> = {
        let mut any: Vec<usize> = used
            .into_iter()
            .filter(|k| reader.roles.contains_key(k))
            .collect();
        any.sort_by_key(|k| (*k != step.slot, *k));
        any
    };
    if any.len() <= 3 {
        let rest: Vec<usize> = reader
            .roles
            .keys()
            .copied()
            .filter(|k| !any.contains(k))
            .collect();
        reader.roles = any
            .iter()
            .chain(&rest)
            .enumerate()
            .map(|(role, k)| (*k, role.min(2)))
            .collect();
    }
    let mut needs: Vec<String> = Vec::new();
    for l in needed.iter().rev() {
        for text in reader.part(terms, &now, &l.part) {
            if !needs.contains(&text) {
                needs.push(text);
            }
        }
    }
    let mover = &system.state.slots[step.slot];
    let location = &system.locations[mover.set][step.from];
    let who = reader.process(terms, step.slot);
    let mut left = Vec::new();
    let to = values[&step.next.slots[step.slot].pc];
    if to != values[&mover.pc] {
        left.push(standing(&system.world.procs[mover.set], &who, to));
    }
    for (leaf, t) in after
        .iter()
        .filter(|(l, t)| values.get(&l.t) != values.get(t))
    {
        if !matches!(&leaf.name, Name::Local(_, n) if n.starts_with("__")) {
            left.push(
                reader
                    .part(terms, &now, &Part::Is(leaf.clone(), values[t]))
                    .pop()
                    .unwrap_or_default(),
            );
        }
    }
    let stuck = Stuck {
        values: params,
        step: Some(format!(
            "the step of {who} at line {} (`{}`)",
            location.line, location.text
        )),
        needs,
        after: left,
        whole: whole(&reader, terms, &seen),
    };
    Ok(Some((stuck, values)))
}

/// The leaves whose value a step may change, with their next value.
fn changed(system: &System<'_>, now: &View, next: &View) -> Vec<(Leaf, T)> {
    let mut out = Vec::new();
    for (name, (t, shape)) in now.globals.iter().filter(|(n, _)| !hidden(system, n)) {
        if let Some((new, _)) = next.globals.get(name).filter(|n| n.0 != *t) {
            out.push((
                Leaf {
                    name: Name::Global(name.clone()),
                    t: *t,
                    shape: *shape,
                },
                *new,
            ));
        }
    }
    for (k, (slot, new)) in now.slots.iter().zip(&next.slots).enumerate() {
        for (name, (t, shape)) in &slot.locals {
            if let Some((new, _)) = new.locals.get(name).filter(|n| n.0 != *t) {
                out.push((
                    Leaf {
                        name: Name::Local(k, name.clone()),
                        t: *t,
                        shape: *shape,
                    },
                    *new,
                ));
            }
        }
    }
    out
}
