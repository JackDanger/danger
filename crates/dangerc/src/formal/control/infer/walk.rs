//! Real runs of small instances, whose states no fact may exclude.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::sync::Arc;

use super::super::eval::{Reading, State};
use super::super::facts::{reads, unknown, view, Row, View};
use super::super::solver::{tracing, Halt};
use super::super::steps::Transition;
use super::super::term::{Known, Memo, Scalar, Sort, Value, T};
use super::states::States;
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
            Sort::Scalar(Scalar::Int) => Value::Int(i128::from(self.roll() % 4)),
            Sort::Scalar(_) => Value::Word(self.roll() % 4),
            Sort::Array(_) => Value::Words(Arc::default(), self.roll() % 2),
            Sort::Map(_) => Value::Table(Arc::default(), 0),
        }
    }
}

/// The terms of a state's words, in one order for every state.
fn leaves(now: &View, v: &View, state: &State) -> Vec<Option<T>> {
    let mut out: Vec<Option<T>> = Vec::new();
    out.extend(now.globals.keys().map(|k| v.globals.get(k).map(|l| l.0)));
    let long = |row: &&Row| words(row).is_some();
    out.extend(now.arrays.iter().filter(|(_, row)| long(row)).map(|(k, _)| v.arrays.get(k).and_then(words)));
    out.extend(now.maps.keys().map(|k| v.maps.get(k).copied()));
    for (k, slot) in now.slots.iter().enumerate() {
        out.push(Some(state.slots[k].pc));
        out.extend(slot.locals.keys().map(|n| v.slots[k].locals.get(n).map(|l| l.0)));
        out.extend(slot.arrays.keys().map(|n| v.slots[k].arrays.get(n).and_then(Row::whole)));
    }
    out
}

struct WalkEnv<'t> {
    claims: Vec<(usize, T, T)>,
    real: bool,
    reason: &'static str,
    vars: Vec<Option<T>>,
    first: Vec<Option<T>>,
    moves: BTreeMap<(usize, u64), Vec<Move<'t>>>,
    fixed_terms: Vec<T>,
}

fn push_unique(out: &mut Vec<u64>, v: u64) {
    if !out.contains(&v) {
        out.push(v);
    }
}

impl<'s> Search<'s, '_> {
    fn build_walk_env(&mut self) -> Result<WalkEnv<'s>, Halt> {
        let system = self.system;
        let mut claims = Vec::new();
        for (g, goal) in self.goals.iter().enumerate().filter(|(_, g)| !g.step) {
            let c = self.stated_by(&system.state, None, goal, Reading::Seen, super::Overflow::Wraps, (&Keys::new(), &[]))?;
            if c.partial {
                continue;
            }
            let mut either: Vec<T> = if goal.helper { Vec::new() } else { c.overflows.iter().map(|s| s.when).collect() };
            either.push(c.holds);
            let unreadable: Vec<T> = c.panics.iter().map(|s| s.when).collect();
            claims.push((g, self.terms.or(&either), self.terms.or(&unreadable)));
        }
        let (real, reason) = match (system.world.weak.is_empty(), system.world.mail.reorders) {
            (true, false) => (true, "a run reaches a state that violates it"),
            (true, true) if !system.world.mail.behind.is_empty() => (false, "the proof lets a message overtake another of its kind, and it fails where one does"),
            (true, true) => (false, "the proof lets messages overtake each other, and it fails where they do"),
            _ => (false, "it fails if a read weaker than `seqcst` returns any value"),
        };
        let now = view(&self.terms, &system.state);
        let vars = leaves(&now, &now, &system.state);
        let every = || system.transitions.iter().chain(&system.mirrored);
        let states: Vec<&State> = std::iter::once(&system.init).chain(every().map(|s| &s.next)).collect();
        let mut unknown = unknown(&self.terms, &system.state, &states);
        unknown.extend(system.witnesses.global_count_vars(&system.state));
        claims.retain(|(_, t, _)| !reads(&self.terms, *t, &unknown));
        let known = |after: Vec<Option<T>>| -> Vec<Option<T>> {
            after.into_iter().zip(&vars).map(|(t, var)| t.filter(|_| var.is_none_or(|var| !unknown.contains(&var)))).collect()
        };
        let first = known(leaves(&now, &view(&self.terms, &system.init), &system.init));
        let mut moves: BTreeMap<(usize, u64), Vec<Move<'s>>> = BTreeMap::new();
        for step in every() {
            let ends = step.sites.iter().filter(|s| s.kind.ends()).map(|s| s.when);
            if step.when.iter().copied().chain(ends).any(|t| reads(&self.terms, t, &unknown)) {
                continue;
            }
            let after = known(leaves(&now, &view(&self.terms, &step.next), &step.next));
            moves.entry((step.slot, step.from as u64)).or_default().push((step, after));
        }
        let mut fixed_terms: Vec<T> = system.params.iter().map(|(_, t, _)| *t).collect();
        for slot in &system.state.slots {
            if system.world.procs[slot.set].symbolic {
                fixed_terms.push(slot.index);
                fixed_terms.push(slot.exists);
            }
        }
        self.unknown = unknown;
        Ok(WalkEnv { claims, real, reason, vars, first, moves, fixed_terms })
    }

    fn check_state_claims(
        &self,
        env: &WalkEnv<'_>,
        here: super::states::State<'_>,
        memo: &mut Memo,
        moved: &[usize],
        failures: &mut BTreeMap<usize, Failure>,
        pick: &mut impl FnMut(Sort) -> Value,
    ) {
        let system = self.system;
        let terms = &self.terms;
        for (g, t, unreadable) in &env.claims {
            if !failures.contains_key(g) && terms.word(*t, memo, pick) == 0 {
                let mut example = self.shown(&here.env());
                if terms.word(*unreadable, memo, pick) == 1 {
                    example.push_str("\n        where reading the claim panics: an index is outside its array, or a value is missing");
                }
                let values = system.params.iter().map(|(name, t, _)| (name.clone(), here.get(*t).map_or(0, |v| v.word()))).collect();
                let name = |slot: &usize| {
                    let slot = &system.state.slots[*slot];
                    let (shape, index) = (&system.world.procs[slot.set], terms.as_bv(slot.index).or_else(|| here.get(slot.index).map(|v| v.word())));
                    if shape.domain.is_some() { format!("{}[{}]", shape.name, index.unwrap_or(0)) } else { shape.name.clone() }
                };
                let movers = moved.iter().map(name).collect();
                failures.insert(
                    *g,
                    Failure { round: 0, real: env.real, reached: true, reason: env.reason.into(), example: Some(example), values, movers, stuck: None, cause: None, contradicted_lemmas: Vec::new() },
                );
            }
        }
    }

    fn valid_assignment(&self, env: &WalkEnv<'_>, param_vals: &[u64]) -> Option<Vec<(T, Value)>> {
        let system = self.system;
        let terms = &self.terms;
        let mut memo = Memo::new(terms.len());
        let mut fixed: Vec<(T, Value)> = Vec::with_capacity(env.fixed_terms.len());
        for ((_, t, _), &v) in system.params.iter().zip(param_vals) {
            let width = terms.width(*t);
            if width < 64 && v >> width != 0 {
                return None;
            }
            fixed.push((*t, Value::Word(v)));
        }
        fixed.iter().for_each(|(t, v)| memo.put(*t, v.clone()));
        let mut counts: BTreeMap<usize, u64> = BTreeMap::new();
        for slot in &system.state.slots {
            let shape = &system.world.procs[slot.set];
            if shape.symbolic {
                let (lo, hi) = (terms.word(shape.lo, &mut memo, &mut Value::zero), terms.word(shape.hi, &mut memo, &mut Value::zero));
                let k = counts.entry(slot.set).or_default();
                let index = lo.wrapping_add(*k);
                fixed.push((slot.index, Value::Word(index)));
                fixed.push((slot.exists, Value::Word(u64::from(index < hi))));
                *k += 1;
            }
        }
        memo.clear();
        fixed.iter().for_each(|(t, v)| memo.put(*t, v.clone()));
        system.state.slots.iter().for_each(|s| memo.put(s.pc, Value::Word(0)));
        let ended = system.start_drawn || system.start_sites.iter().any(|s| s.kind.ends() && terms.word(s.when, &mut memo, &mut Value::zero) == 1);
        if !system.world.counted.is_empty() {
            let begun: Vec<(T, Value)> = env.vars.iter().zip(&env.first).filter_map(|(var, t)| Some(((*var)?, terms.value((*t)?, &mut memo, &mut Value::zero)))).collect();
            begun.into_iter().for_each(|(var, v)| memo.put(var, v));
        }
        if ended || system.shape.iter().any(|t| terms.word(*t, &mut memo, &mut Value::zero) == 0) {
            return None;
        }
        Some(fixed)
    }

    fn valid_assignments(&self, env: &WalkEnv<'_>, max_rounds: usize) -> Vec<Vec<(T, Value)>> {
        let params = &self.system.params;
        if params.is_empty() {
            return self.valid_assignment(env, &[]).into_iter().collect();
        }
        let choices: Vec<Vec<u64>> = params
            .iter()
            .map(|(_, _, given)| {
                let mut vals = Vec::new();
                if let Some(g) = *given {
                    push_unique(&mut vals, g);
                    push_unique(&mut vals, g.saturating_add(1));
                    push_unique(&mut vals, g.saturating_add(2));
                    if g > 1 {
                        push_unique(&mut vals, g - 1);
                    }
                    if g > 0 && g <= 64 {
                        push_unique(&mut vals, g.saturating_mul(2));
                    }
                }
                for v in [1, 2, 3, 4, 5, 6, 8, 10] {
                    push_unique(&mut vals, v);
                }
                vals
            })
            .collect();
        let base: Vec<u64> = choices.iter().map(|c| c[0]).collect();
        let mut candidates: Vec<Vec<u64>> = vec![base.clone()];
        for i in 0..params.len() {
            for &v in choices[i].iter().skip(1) {
                let mut next = base.clone();
                next[i] = v;
                candidates.push(next);
            }
        }
        for delta in 1..=4u64 {
            candidates.push(base.iter().map(|v| v.saturating_add(delta)).collect());
        }
        if params.len() >= 2 {
            let limit = 3usize;
            for i in 0..params.len().min(3) {
                for j in (i + 1)..params.len().min(3) {
                    for &vi in choices[i].iter().take(limit) {
                        for &vj in choices[j].iter().take(limit) {
                            let mut next = base.clone();
                            next[i] = vi;
                            next[j] = vj;
                            candidates.push(next);
                        }
                    }
                }
            }
        }
        let mut seen = BTreeSet::new();
        let mut out = Vec::new();
        for cand in candidates.into_iter().take(64) {
            if !seen.insert(cand.clone()) {
                continue;
            }
            if let Some(fixed) = self.valid_assignment(env, &cand) {
                out.push(fixed);
                if out.len() >= max_rounds {
                    break;
                }
            }
        }
        out
    }

    /// Walks at random from initial states, and keeps every state and any claim that one violates.
    pub(super) fn walk(&mut self, steps: usize, failures: &mut BTreeMap<usize, Failure>) -> Result<(), Halt> {
        let started = tracing().then(std::time::Instant::now);
        let walked = self.stroll(steps, failures);
        if let Some(started) = started {
            eprintln!("danger prove: walk of {steps} runs, {} states, {} claims fail, {:.0} ms", self.reached.len(), failures.len(), started.elapsed().as_secs_f64() * 1e3);
        }
        walked
    }

    /// Runs bounded exhaustive BFS across valid parameter assignments and records every reached state.
    pub(super) fn explore(&mut self, max_states: usize, failures: &mut BTreeMap<usize, Failure>) -> Result<(), Halt> {
        let started = tracing().then(std::time::Instant::now);
        if self.system.start_drawn {
            return Ok(());
        }
        let env = self.build_walk_env()?;
        let assignments = self.valid_assignments(&env, 4);
        if assignments.is_empty() {
            return Ok(());
        }
        let per_round = (max_states / assignments.len().max(1)).max(64);
        let system = self.system;
        let terms = &self.terms;
        let mut memo = Memo::new(terms.len());
        let slots = system.state.slots.len();
        for fixed in assignments {
            if self.reached.len() == 0 {
                let order: Vec<T> = fixed.iter().map(|(t, _)| *t).chain(env.vars.iter().flatten().copied()).collect();
                self.reached = States::of(&order);
            }
            self.reached.forget();
            memo.clear();
            fixed.iter().for_each(|(t, v)| memo.put(*t, v.clone()));
            let init_state: Vec<Option<Value>> = env.first.iter().map(|t| t.map(|t| terms.value(t, &mut memo, &mut Value::zero))).collect();
            let known = env.vars.iter().zip(&init_state).filter(|(var, _)| var.is_some()).map(|(_, v)| v.as_ref());
            let (init_k, fresh) = self.reached.insert(fixed.iter().map(|(_, v)| Some(v)).chain(known));
            let mut queue = VecDeque::new();
            let mut round_states = 1usize;
            if fresh {
                let here = self.reached.get(init_k);
                here.show(&mut memo);
                self.check_state_claims(&env, here, &mut memo, &[], failures, &mut Value::zero);
                queue.push_back((init_k, Vec::new()));
            }
            while let Some((state_k, moved)) = queue.pop_front() {
                if round_states >= per_round {
                    break;
                }
                let here = self.reached.get(state_k);
                here.show(&mut memo);
                let mut next_rows: Vec<(Vec<Option<Value>>, usize)> = Vec::new();
                for slot in 0..slots {
                    let at = terms.word(system.state.slots[slot].pc, &mut memo, &mut Value::zero);
                    let Some(all) = env.moves.get(&(slot, at)) else { continue };
                    for (step, after) in all {
                        if step.drawn {
                            continue;
                        }
                        let arrivals = messages::arrivals(step, system, &memo, terms);
                        let options: Vec<&[(T, u64)]> = if arrivals.is_empty() { vec![&[]] } else { arrivals.iter().map(Vec::as_slice).collect() };
                        for choice in options {
                            let mark = memo.mark();
                            choice.iter().for_each(|(t, v)| memo.put(*t, Value::Word(*v)));
                            let runs = step.when.iter().all(|t| terms.word(*t, &mut memo, &mut Value::zero) == 1)
                                && !step.sites.iter().any(|s| s.kind.ends() && terms.word(s.when, &mut memo, &mut Value::zero) == 1);
                            if runs {
                                let state = after.iter().map(|t| t.map(|t| terms.value(t, &mut memo, &mut Value::zero))).collect();
                                next_rows.push((state, slot));
                            }
                            memo.back(mark);
                        }
                    }
                }
                for (next_state, slot) in next_rows {
                    let known = env.vars.iter().zip(&next_state).filter(|(var, _)| var.is_some()).map(|(_, v)| v.as_ref());
                    let (next_k, fresh) = self.reached.insert(fixed.iter().map(|(_, v)| Some(v)).chain(known));
                    if fresh {
                        round_states += 1;
                        let mut next_moved = moved.clone();
                        next_moved.push(slot);
                        let next_here = self.reached.get(next_k);
                        next_here.show(&mut memo);
                        self.check_state_claims(&env, next_here, &mut memo, &next_moved, failures, &mut Value::zero);
                        if round_states < per_round {
                            queue.push_back((next_k, next_moved));
                        }
                    }
                }
                self.meter.charge(memo.work())?;
            }
        }
        if let Some(started) = started {
            eprintln!("danger prove: explore bfs, {} states, {} claims fail, {:.0} ms", self.reached.len(), failures.len(), started.elapsed().as_secs_f64() * 1e3);
        }
        Ok(())
    }

    /// Imports externally explored state snapshots into `self.reached` for measured-fact mining.
    #[cfg_attr(not(test), allow(dead_code))]
    pub(super) fn import_states(&mut self, snapshots: &[BTreeMap<T, Value>]) -> usize {
        let now = view(&self.terms, &self.system.state);
        let vars = leaves(&now, &now, &self.system.state);
        let mut order: Vec<T> = self.system.params.iter().map(|(_, t, _)| *t).collect();
        for slot in &self.system.state.slots {
            if self.system.world.procs[slot.set].symbolic {
                order.push(slot.index);
                order.push(slot.exists);
            }
        }
        order.extend(vars.into_iter().flatten());
        if self.reached.len() == 0 {
            self.reached = States::of(&order);
        }
        let mut added = 0;
        for snap in snapshots {
            let (_, fresh) = self.reached.insert(order.iter().map(|t| snap.get(t)));
            if fresh {
                added += 1;
            }
        }
        added
    }

    fn stroll(&mut self, steps: usize, failures: &mut BTreeMap<usize, Failure>) -> Result<(), Halt> {
        let system = self.system;
        let env = self.build_walk_env()?;
        let terms = &self.terms;
        let mut dice = Dice(0x9e37_79b9_7f4a_7c15);
        let mut memo = Memo::new(terms.len());
        let mut taken = 0;
        for round in 0..ROUNDS {
            let mut fixed: Vec<(T, Value)> = Vec::new();
            for (_, t, given) in &system.params {
                let v = given.filter(|_| round == 0).unwrap_or_else(|| dice.roll() % 5 + 1);
                fixed.push((*t, Value::Word(v)));
            }
            memo.clear();
            fixed.iter().for_each(|(t, v)| memo.put(*t, v.clone()));
            let mut counts: BTreeMap<usize, u64> = BTreeMap::new();
            for slot in &system.state.slots {
                let shape = &system.world.procs[slot.set];
                if shape.symbolic {
                    let mut value = |t| terms.word(t, &mut memo, &mut |s| dice.pick(s));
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
            system.state.slots.iter().for_each(|s| memo.put(s.pc, Value::Word(0)));
            let ended = system.start_drawn || system.start_sites.iter().any(|s| s.kind.ends() && terms.word(s.when, &mut memo, &mut |s| dice.pick(s)) == 1);
            if !system.world.counted.is_empty() {
                let begun: Vec<(T, Value)> = env.vars.iter().zip(&env.first).filter_map(|(var, t)| Some(((*var)?, terms.value((*t)?, &mut memo, &mut |s| dice.pick(s))))).collect();
                begun.into_iter().for_each(|(var, v)| memo.put(var, v));
            }
            if ended || system.shape.iter().any(|t| terms.word(*t, &mut memo, &mut |s| dice.pick(s)) == 0) {
                continue;
            }
            if self.reached.len() == 0 {
                let order: Vec<T> = fixed.iter().map(|(t, _)| *t).chain(env.vars.iter().flatten().copied()).collect();
                self.reached = States::of(&order);
            }
            self.reached.forget();
            let most = steps * (round + 1) / ROUNDS;
            while taken < most {
                taken += 1;
                memo.clear();
                fixed.iter().for_each(|(t, v)| memo.put(*t, v.clone()));
                let mut state: Vec<Option<Value>> = env.first.iter().map(|t| t.map(|t| terms.value(t, &mut memo, &mut |s| dice.pick(s)))).collect();
                let schedule = [Schedule::Uniform, Schedule::Bursts, Schedule::Ranks, Schedule::Ranks][dice.roll() as usize % 4];
                let mut order: Vec<usize> = (0..system.state.slots.len()).collect();
                dice.shuffle(&mut order);
                let mut moved: Vec<usize> = Vec::new();
                for _ in 0..LENGTH {
                    let known = env.vars.iter().zip(&state).filter(|(var, _)| var.is_some()).map(|(_, v)| v.as_ref());
                    let (k, fresh) = self.reached.insert(fixed.iter().map(|(_, v)| Some(v)).chain(known));
                    let here = self.reached.get(k);
                    here.show(&mut memo);
                    if fresh {
                        self.check_state_claims(&env, here, &mut memo, &moved, failures, &mut |s| dice.pick(s));
                    }
                    let turn = dice.roll() % 16;
                    if matches!(schedule, Schedule::Uniform) || turn == 0 {
                        dice.shuffle(&mut order);
                    }
                    let mut next = None;
                    for n in 0..order.len() {
                        let slot = order[n];
                        let at = terms.word(system.state.slots[slot].pc, &mut memo, &mut |s| dice.pick(s));
                        let Some(all) = env.moves.get(&(slot, at)) else { continue };
                        let turn = dice.roll() as usize;
                        for k in 0..all.len() {
                            let (step, after) = &all[(k + turn) % all.len()];
                            let arrivals = messages::arrivals(step, system, &memo, terms);
                            let chosen = (!arrivals.is_empty()).then(|| dice.roll() as usize % arrivals.len());
                            let mark = memo.mark();
                            chosen.iter().flat_map(|c| &arrivals[*c]).for_each(|(t, v)| memo.put(*t, Value::Word(*v)));
                            let mut pick = |s| dice.pick(s);
                            let runs = !step.drawn
                                && step.when.iter().all(|t| terms.word(*t, &mut memo, &mut pick) == 1)
                                && !step.sites.iter().any(|s| s.kind.ends() && terms.word(s.when, &mut memo, &mut pick) == 1);
                            if runs {
                                moved.push(slot);
                                if matches!(schedule, Schedule::Bursts) {
                                    order[..=n].rotate_right(1);
                                }
                                next = Some(after.iter().map(|t| t.map(|t| terms.value(t, &mut memo, &mut pick))).collect());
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
