//! Real runs of small instances, whose states no fact may exclude.

use std::collections::{BTreeMap, HashSet};

use super::super::eval::{Reading, State};
use super::super::facts::{reads, unknown, view, Row, View};
use super::super::solver::Halt;
use super::super::steps::Transition;
use super::super::term::{Env, Known, Memo, Scalar, Sort, Value, T};
use super::{messages, words, Failure, Keys, Search};

const LENGTH: usize = 240;
const ROUNDS: usize = 24;

/// How a walk chooses the process that runs next. Under a uniform choice alone no process ever
/// falls far behind the others, and facts that a slow one refutes would look true.
#[derive(Clone, Copy)]
enum Schedule {
    Uniform,
    /// The same process goes on, mostly.
    Bursts,
    /// The first process in a random order that can run, and now and then a new order.
    Ranks,
}

/// A step, and the words of the state after it.
type Move<'t> = (&'t Transition, Vec<Option<T>>);

struct Dice(u64);

impl Dice {
    fn roll(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    fn shuffle(&mut self, all: &mut [usize]) {
        for k in (1..all.len()).rev() {
            all.swap(k, self.roll() as usize % (k + 1));
        }
    }

    fn pick(&mut self, sort: Sort) -> Value {
        match sort {
            Sort::Scalar(Scalar::Bool) => Value::Word(self.roll() & 1),
            Sort::Scalar(_) => Value::Word(self.roll() % 4),
            Sort::Array(_) => Value::Words(BTreeMap::new(), self.roll() % 2),
            Sort::Map(_) => Value::Table(BTreeMap::new(), 0),
        }
    }
}

/// The terms of a state's words, in one order for every state.
fn leaves(now: &View, v: &View, state: &State) -> Vec<Option<T>> {
    let mut out: Vec<Option<T>> = Vec::new();
    out.extend(now.globals.keys().map(|k| v.globals.get(k).map(|l| l.0)));
    let long = |row: &&Row| words(row).is_some();
    out.extend(
        now.arrays
            .iter()
            .filter(|(_, row)| long(row))
            .map(|(k, _)| v.arrays.get(k).and_then(words)),
    );
    out.extend(now.maps.keys().map(|k| v.maps.get(k).copied()));
    for (k, slot) in now.slots.iter().enumerate() {
        out.push(Some(state.slots[k].pc));
        out.extend(
            slot.locals
                .keys()
                .map(|n| v.slots[k].locals.get(n).map(|l| l.0)),
        );
        out.extend(
            slot.arrays
                .keys()
                .map(|n| v.slots[k].arrays.get(n).copied()),
        );
    }
    out
}

impl Search<'_, '_> {
    /// Walks at random from initial states, and keeps every state and any claim that one violates.
    pub(super) fn walk(
        &mut self,
        steps: usize,
        failures: &mut BTreeMap<usize, Failure>,
    ) -> Result<(), Halt> {
        let system = self.system;
        let mut claims = Vec::new();
        for (g, goal) in self.goals.iter().enumerate().filter(|(_, g)| !g.step) {
            let c = self.stated_by(
                &system.state,
                None,
                goal,
                Reading::Seen,
                super::Overflow::Wraps,
                (&Keys::new(), &[]),
            )?;
            if c.partial {
                continue;
            }
            let mut either: Vec<T> = if goal.helper {
                Vec::new()
            } else {
                c.overflows.iter().map(|s| s.when).collect()
            };
            either.push(c.holds);
            let unreadable: Vec<T> = c.panics.iter().map(|s| s.when).collect();
            claims.push((g, self.terms.or(&either), self.terms.or(&unreadable)));
        }
        let (real, reason) = match (system.world.weak.is_empty(), system.world.mail.reorders) {
            (true, false) => (true, "a run reaches a state that violates it"),
            (true, true) => (
                false,
                "the proof lets messages overtake each other, and it fails where they do",
            ),
            _ => (
                false,
                "it fails if a read weaker than `seqcst` returns any value",
            ),
        };
        let now = view(&self.terms, &system.state);
        let vars = leaves(&now, &now, &system.state);
        let every = || system.transitions.iter().chain(&system.mirrored);
        let states: Vec<&State> = std::iter::once(&system.init)
            .chain(every().map(|s| &s.next))
            .collect();
        let unknown = unknown(&self.terms, &system.state, &states);
        claims.retain(|(_, t, _)| !reads(&self.terms, *t, &unknown));
        let known = |after: Vec<Option<T>>| -> Vec<Option<T>> {
            after
                .into_iter()
                .zip(&vars)
                .map(|(t, var)| t.filter(|_| var.is_none_or(|var| !unknown.contains(&var))))
                .collect()
        };
        let first = known(leaves(&now, &view(&self.terms, &system.init), &system.init));
        let mut moves: BTreeMap<(usize, u64), Vec<Move<'_>>> = BTreeMap::new();
        for step in every() {
            let ends = step.sites.iter().filter(|s| s.kind.ends()).map(|s| s.when);
            if step
                .when
                .iter()
                .copied()
                .chain(ends)
                .any(|t| reads(&self.terms, t, &unknown))
            {
                continue;
            }
            let after = known(leaves(&now, &view(&self.terms, &step.next), &step.next));
            moves
                .entry((step.slot, step.from as u64))
                .or_default()
                .push((step, after));
        }
        self.unknown = unknown;
        let terms = &self.terms;
        let mut dice = Dice(0x9e37_79b9_7f4a_7c15);
        let mut memo = Memo::new(terms.len());
        let mut taken = 0;
        for round in 0..ROUNDS {
            let mut fixed: Vec<(T, Value)> = Vec::new();
            for (_, t, given) in &system.params {
                let v = given
                    .filter(|_| round == 0)
                    .unwrap_or_else(|| dice.roll() % 5 + 1);
                fixed.push((*t, Value::Word(v)));
            }
            memo.clear();
            fixed.iter().for_each(|(t, v)| memo.put(*t, v.clone()));
            let mut counts: BTreeMap<usize, u64> = BTreeMap::new();
            for slot in &system.state.slots {
                let shape = &system.world.procs[slot.set];
                if shape.symbolic {
                    let mut value = |t| terms.value(t, &mut memo, &mut |s| dice.pick(s)).word();
                    let (lo, hi) = (value(shape.lo), value(shape.hi));
                    let k = counts.entry(slot.set).or_default();
                    let index = lo.wrapping_add(*k);
                    fixed.push((slot.index, Value::Word(index)));
                    fixed.push((slot.exists, Value::Word(u64::from(index < hi))));
                    *k += 1;
                }
            }
            memo.clear();
            fixed.iter().for_each(|(t, v)| memo.put(*t, v.clone()));
            system
                .state
                .slots
                .iter()
                .for_each(|s| memo.put(s.pc, Value::Word(0)));
            let ended = system.start_drawn
                || system.start_sites.iter().any(|s| {
                    s.kind.ends()
                        && terms.value(s.when, &mut memo, &mut |s| dice.pick(s)).word() == 1
                });
            if ended
                || system
                    .shape
                    .iter()
                    .any(|t| terms.value(*t, &mut memo, &mut |s| dice.pick(s)).word() == 0)
            {
                continue;
            }
            let mut seen: HashSet<String> = HashSet::new();
            let most = steps * (round + 1) / ROUNDS;
            while taken < most {
                taken += 1;
                memo.clear();
                fixed.iter().for_each(|(t, v)| memo.put(*t, v.clone()));
                let mut state: Vec<Option<Value>> = first
                    .iter()
                    .map(|t| t.map(|t| terms.value(t, &mut memo, &mut |s| dice.pick(s))))
                    .collect();
                let schedule = [
                    Schedule::Uniform,
                    Schedule::Bursts,
                    Schedule::Ranks,
                    Schedule::Ranks,
                ][dice.roll() as usize % 4];
                let mut order: Vec<usize> = (0..system.state.slots.len()).collect();
                dice.shuffle(&mut order);
                for _ in 0..LENGTH {
                    memo.clear();
                    let mut env = Env::default();
                    let known = vars
                        .iter()
                        .zip(&state)
                        .filter_map(|(var, v)| Some(((*var)?, v.clone()?)));
                    for (t, v) in fixed.iter().cloned().chain(known) {
                        memo.put(t, v.clone());
                        env.insert(t, v);
                    }
                    if seen.insert(format!("{state:?}")) {
                        for (g, t, unreadable) in &claims {
                            if !failures.contains_key(g)
                                && terms.value(*t, &mut memo, &mut |s| dice.pick(s)).word() == 0
                            {
                                let mut example = self.shown(&env);
                                if terms
                                    .value(*unreadable, &mut memo, &mut |s| dice.pick(s))
                                    .word()
                                    == 1
                                {
                                    example.push_str("\n        where reading the claim panics: an index is outside its array, or a value is missing");
                                }
                                let values = system
                                    .params
                                    .iter()
                                    .map(|(name, t, _)| {
                                        (name.clone(), Known::get(&env, *t).map_or(0, Value::word))
                                    })
                                    .collect();
                                failures.insert(
                                    *g,
                                    Failure {
                                        round: 0,
                                        real,
                                        reached: true,
                                        reason: reason.into(),
                                        example: Some(example),
                                        values,
                                        stuck: None,
                                    },
                                );
                            }
                        }
                        self.reached.push(env);
                    }
                    let turn = dice.roll() % 16;
                    if matches!(schedule, Schedule::Uniform) || turn == 0 {
                        dice.shuffle(&mut order);
                    }
                    let mut next = None;
                    for n in 0..order.len() {
                        let slot = order[n];
                        let at = terms
                            .value(system.state.slots[slot].pc, &mut memo, &mut |s| {
                                dice.pick(s)
                            })
                            .word();
                        let Some(all) = moves.get(&(slot, at)) else {
                            continue;
                        };
                        let turn = dice.roll() as usize;
                        for k in 0..all.len() {
                            let (step, after) = &all[(k + turn) % all.len()];
                            let arrivals = messages::arrivals(step, system, &memo, terms);
                            let chosen = (!arrivals.is_empty())
                                .then(|| dice.roll() as usize % arrivals.len());
                            let mark = memo.mark();
                            chosen
                                .iter()
                                .flat_map(|c| &arrivals[*c])
                                .for_each(|(t, v)| memo.put(*t, Value::Word(*v)));
                            let mut pick = |s| dice.pick(s);
                            let runs = !step.drawn
                                && step
                                    .when
                                    .iter()
                                    .all(|t| terms.value(*t, &mut memo, &mut pick).word() == 1)
                                && !step.sites.iter().any(|s| {
                                    s.kind.ends()
                                        && terms.value(s.when, &mut memo, &mut pick).word() == 1
                                });
                            if runs {
                                if matches!(schedule, Schedule::Bursts) {
                                    order[..=n].rotate_right(1);
                                }
                                next = Some(
                                    after
                                        .iter()
                                        .map(|t| t.map(|t| terms.value(t, &mut memo, &mut pick)))
                                        .collect(),
                                );
                                break;
                            }
                            memo.back(mark);
                        }
                        if next.is_some() {
                            break;
                        }
                    }
                    let Some(after) = next else { break };
                    state = after;
                    taken += 1;
                    if taken >= most {
                        break;
                    }
                }
                self.meter.charge(memo.work())?;
            }
        }
        Ok(())
    }
}
