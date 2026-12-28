//! Shows that an overflow is reachable when only a run of billions of steps gets there.
//!
//! One process repeats a loop while the others stay where they start. Each round adds the same
//! amounts to the same words, so round `k` starts from a state that is linear in `k`. The solver
//! confirms that every round leads to the next one unless it overflows, and that some round does.

use std::collections::{BTreeMap, BTreeSet, HashSet};

use super::super::eval::{Kind, State};
use super::super::facts::view;
use super::super::solver::{Halt, Verdict};
use super::super::term::{Env, Sort, Value, T};
use super::{Gap, Search};

const STEPS: usize = 60;
/// Constants to try for the values a step draws.
const DRAWS: u64 = 3;

/// One step of the run: which transition, from which values, and what it drew.
struct Taken {
    step: usize,
    from: Vec<u64>,
    drew: Vec<(T, u64)>,
}

impl Search<'_, '_> {
    /// The scalars of a state, or nothing if it holds an array, whose words this does not follow.
    fn scalars(&self, state: &State) -> Option<Vec<T>> {
        let seen = view(&self.terms, state);
        if !seen.whole().is_empty() {
            return None;
        }
        let mut out: Vec<T> = seen.globals.values().map(|l| l.0).collect();
        for (slot, shown) in state.slots.iter().zip(&seen.slots) {
            out.push(slot.pc);
            out.extend(shown.locals.values().map(|l| l.0));
        }
        Some(out)
    }

    pub(super) fn pumped(&mut self) -> Result<Option<Gap>, Halt> {
        let system = self.system;
        if !system.world.weak.is_empty()
            || system.start_drawn
            || system.start_sites.iter().any(|s| s.kind.ends())
            || system.transitions.iter().any(|t| t.drawn)
            || !system
                .transitions
                .iter()
                .any(|t| t.sites.iter().any(|s| s.kind == Kind::Overflow))
        {
            return Ok(None);
        }
        let mut movers: BTreeMap<usize, usize> = BTreeMap::new();
        for t in &system.transitions {
            movers
                .entry(system.state.slots[t.slot].set)
                .or_insert(t.slot);
        }
        for slot in movers.into_values() {
            if let Some(gap) = self.pump(slot)? {
                return Ok(Some(gap));
            }
        }
        Ok(None)
    }

    fn pump(&mut self, slot: usize) -> Result<Option<Gap>, Halt> {
        let system = self.system;
        let (Some(vars), Some(first)) = (self.scalars(&system.state), self.scalars(&system.init))
        else {
            return Ok(None);
        };
        let mut nexts: BTreeMap<usize, Vec<T>> = BTreeMap::new();
        for (k, t) in system
            .transitions
            .iter()
            .enumerate()
            .filter(|(_, t)| t.slot == slot)
        {
            match self.scalars(&t.next) {
                Some(next) if next.len() == vars.len() => drop(nexts.insert(k, next)),
                _ => return Ok(None),
            }
        }
        let mut fixed = Env::default();
        for (_, t, given) in &system.params {
            let Some(v) = given else { return Ok(None) };
            fixed.insert(*t, Value::Word(*v));
        }
        let mut zero = |_: Sort| Value::Word(0);
        let mut counts: BTreeMap<usize, u64> = BTreeMap::new();
        for s in &system.state.slots {
            let shape = &system.world.procs[s.set];
            if shape.symbolic {
                let (lo, hi) = (
                    self.terms.value(shape.lo, &mut fixed, &mut zero).word(),
                    self.terms.value(shape.hi, &mut fixed, &mut zero).word(),
                );
                let k = counts.entry(s.set).or_default();
                fixed.insert(s.index, Value::Word(lo.wrapping_add(*k)));
                fixed.insert(s.exists, Value::Word(u64::from(lo.wrapping_add(*k) < hi)));
                *k += 1;
            }
        }
        let mut memo = fixed.clone();
        let mut now: Vec<u64> = first
            .iter()
            .map(|t| self.terms.value(*t, &mut memo, &mut zero).word())
            .collect();
        let mut run: Vec<Taken> = Vec::new();
        while run.len() < STEPS {
            let mut env = fixed.clone();
            env.extend(vars.iter().zip(&now).map(|(t, v)| (*t, Value::Word(*v))));
            let mut found = None;
            'draws: for draw in 0..DRAWS {
                for (k, next) in &nexts {
                    let t = &system.transitions[*k];
                    let mut here = env.clone();
                    let mut pick = |_: Sort| Value::Word(draw);
                    let runs = t
                        .when
                        .iter()
                        .all(|w| self.terms.value(*w, &mut here, &mut pick).word() == 1)
                        && !t.sites.iter().any(|s| {
                            s.kind.ends()
                                && self.terms.value(s.when, &mut here, &mut pick).word() == 1
                        });
                    if runs {
                        let after: Vec<u64> = next
                            .iter()
                            .map(|t| self.terms.value(*t, &mut here, &mut pick).word())
                            .collect();
                        let drew = here
                            .iter()
                            .filter(|(t, _)| self.terms.is_constant(**t) && !env.contains_key(t));
                        let mut drew: Vec<(T, u64)> = drew.map(|(t, v)| (*t, v.word())).collect();
                        drew.sort_unstable();
                        found = Some((
                            Taken {
                                step: *k,
                                from: now.clone(),
                                drew,
                            },
                            after,
                        ));
                        break 'draws;
                    }
                }
            }
            let Some((taken, after)) = found else {
                return Ok(None);
            };
            run.push(taken);
            now = after;
            for start in (0..run.len()).rev() {
                let length = run.len() - start;
                let same = start >= length
                    && (0..length).all(|k| {
                        run[start + k].step == run[start - length + k].step
                            && run[start + k].drew == run[start - length + k].drew
                    });
                if same && self.steady(&run[start - length..], length, &now, &vars) {
                    return self.confirm(
                        start,
                        &run[start..],
                        &run[start - length..start],
                        &vars,
                        &nexts,
                        &fixed,
                    );
                }
            }
        }
        Ok(None)
    }

    /// Whether the last two rounds changed every scalar by the same amount.
    fn steady(&self, rounds: &[Taken], length: usize, now: &[u64], vars: &[T]) -> bool {
        let at = |k: usize| rounds.get(k).map_or(now, |t| t.from.as_slice());
        let gap =
            |v: usize, a: usize, b: usize| at(b)[v].wrapping_sub(at(a)[v]) & self.mask(vars[v]);
        (0..vars.len()).all(|v| gap(v, 0, length) == gap(v, length, 2 * length))
            && (0..vars.len()).any(|v| gap(v, 0, length) != 0)
    }

    fn mask(&self, t: T) -> u64 {
        match self.terms.sort(t) {
            Sort::Scalar(super::Scalar::Bv(w)) if w < 64 => (1 << w) - 1,
            Sort::Scalar(super::Scalar::Bool) => 1,
            _ => u64::MAX,
        }
    }

    /// The number of whole rounds before the first overflow and its line. The first round, the last
    /// whole one and the one that overflows are worked out with exact values, step by step.
    fn ends(
        &self,
        round: &[Taken],
        grows: &[Vec<u64>],
        vars: &[T],
        nexts: &BTreeMap<usize, Vec<T>>,
        fixed: &Env,
    ) -> Option<(u64, u32)> {
        let at = |n: usize, v: usize, k: u64| {
            round[n].from[v].wrapping_add(grows[n][v].wrapping_mul(k)) & self.mask(vars[v])
        };
        let mut rounds = BTreeSet::from([0]);
        for (n, v) in (0..round.len())
            .flat_map(|n| (0..vars.len()).map(move |v| (n, v)))
            .filter(|(n, v)| grows[*n][*v] != 0)
        {
            let (from, by, most) = (round[n].from[v], grows[n][v], self.mask(vars[v]));
            for last in [
                (most - from) / by,
                (most / 2).saturating_sub(from) / by,
                from / (most - by + 1),
            ] {
                rounds.extend([last.saturating_sub(1), last, last.saturating_add(1)]);
            }
        }
        for k in rounds {
            for (n, taken) in round.iter().enumerate() {
                let mut env = fixed.clone();
                env.extend((0..vars.len()).map(|v| (vars[v], Value::Word(at(n, v, k)))));
                env.extend(taken.drew.iter().map(|(t, v)| (*t, Value::Word(*v))));
                let mut unknown = false;
                let mut pick = |_: Sort| {
                    unknown = true;
                    Value::Word(0)
                };
                let step = &self.system.transitions[taken.step];
                let runs = step
                    .when
                    .iter()
                    .all(|t| self.terms.value(*t, &mut env, &mut pick).word() == 1);
                let hit = step.sites.iter().find(|s| {
                    s.kind.ends() && self.terms.value(s.when, &mut env, &mut pick).word() == 1
                });
                let hit = hit.map(|s| (s.kind, s.line));
                let next = |v: usize| {
                    if n + 1 == round.len() {
                        at(0, v, k.wrapping_add(1))
                    } else {
                        at(n + 1, v, k)
                    }
                };
                let leads = hit.is_some()
                    || (0..vars.len()).all(|v| {
                        self.terms
                            .value(nexts[&taken.step][v], &mut env, &mut pick)
                            .word()
                            == next(v)
                    });
                if !runs || !leads || unknown {
                    return None;
                }
                match hit {
                    Some((Kind::Overflow, line)) => return Some((k, line)),
                    Some(_) => return None,
                    None => {}
                }
            }
        }
        None
    }

    fn confirm(
        &mut self,
        prefix: usize,
        round: &[Taken],
        before: &[Taken],
        vars: &[T],
        nexts: &BTreeMap<usize, Vec<T>>,
        fixed: &Env,
    ) -> Result<Option<Gap>, Halt> {
        let system = self.system;
        let k = self
            .terms
            .fresh("the round", Sort::Scalar(super::Scalar::Bv(64)));
        let grows = |(at, was): (&Taken, &Taken)| {
            (0..vars.len())
                .map(|v| at.from[v].wrapping_sub(was.from[v]) & self.mask(vars[v]))
                .collect()
        };
        let grows: Vec<Vec<u64>> = round.iter().zip(before).map(grows).collect();
        let mut constants: Vec<(T, u64)> = fixed.iter().map(|(t, v)| (*t, v.word())).collect();
        constants.sort_unstable();
        let mut z3 = self.solver()?;
        let mut hit: Option<u32> = None;
        for (n, taken) in round.iter().enumerate() {
            let (after, wrapped) = ((n + 1) % round.len(), n + 1 == round.len());
            let step = &system.transitions[taken.step];
            let mut given = Vec::new();
            for (t, v) in constants.iter().chain(&taken.drew) {
                given.push(self.is(*t, *v));
            }
            let mut leads = step.when.clone();
            for (v, var) in vars.iter().enumerate() {
                let here = self.linear(*var, taken.from[v], grows[n][v], k);
                given.push(self.terms.eq(*var, here));
                let mut there = self.linear(*var, round[after].from[v], grows[after][v], k);
                if wrapped {
                    there = self.plus(there, grows[after][v]);
                }
                leads.push(self.terms.eq(nexts[&taken.step][v], there));
            }
            let mut goes = vec![self.terms.and(&leads)];
            let mut calm = Vec::new();
            for site in &step.sites {
                match site.kind {
                    Kind::Overflow => goes.push(site.when),
                    Kind::Panic => calm.push(self.terms.not(site.when)),
                    Kind::Ghost | Kind::Unread => {}
                }
            }
            z3.reset()?;
            let mut declared = HashSet::new();
            self.assume(&mut z3, &given, &mut declared)?;
            for site in step.sites.iter().filter(|s| s.kind == Kind::Overflow) {
                if hit.is_some_and(|line| line <= site.line) {
                    continue;
                }
                let safe = self.terms.not(site.when);
                if self.refute(&mut z3, &[safe], &mut declared)? == Verdict::Sat {
                    hit = Some(site.line);
                }
                z3.send("(pop)\n")?;
            }
            calm.push(self.terms.or(&goes));
            let verdict = self.refute(&mut z3, &calm, &mut declared)?;
            if verdict != Verdict::Unsat {
                return Ok(None);
            }
        }
        self.solvers.lock().unwrap().push(z3);
        if hit.is_none() {
            return Ok(None);
        }
        let Some((times, line)) = self.ends(round, &grows, vars, nexts, fixed) else {
            return Ok(None);
        };
        let slot = system.transitions[round[0].step].slot;
        let set = system.state.slots[slot].set;
        let mut lines: Vec<u32> = round
            .iter()
            .map(|t| system.locations[set][system.transitions[t.step].from].line)
            .filter(|l| *l > 0)
            .collect();
        lines.dedup();
        let lines: Vec<String> = lines.iter().map(u32::to_string).collect();
        Ok(Some(Gap {
            line: Some(line),
            kind: Some(Kind::Overflow),
            real: true,
            pumped: true,
            reason: format!(
                "after {prefix} steps, one `{}` repeating lines {} {times} times overflows here. No run was taken that far: the solver shows that each round leads to the next, and the first and last rounds were worked out exactly",
                system.world.procs[set].name,
                lines.join(", ")
            ),
            example: None,
            values: Vec::new(),
        }))
    }

    fn is(&mut self, t: T, v: u64) -> T {
        if self.terms.sort(t) == super::super::term::BOOL {
            return if v == 1 { t } else { self.terms.not(t) };
        }
        let w = self.terms.width(t);
        let v = self.terms.bv(w, v);
        self.terms.eq(t, v)
    }

    /// `base + grows * k` in the sort of `var`. A Boolean never grows.
    fn linear(&mut self, var: T, base: u64, grows: u64, k: T) -> T {
        if self.terms.sort(var) == super::super::term::BOOL {
            return self.terms.bool(base == 1);
        }
        let w = self.terms.width(var);
        let (base, grows) = (self.terms.bv(w, base), self.terms.bv(w, grows));
        let k = self.terms.resize(k, w, false);
        let more = self.terms.bin("bvmul", k, grows);
        self.terms.bin("bvadd", base, more)
    }

    fn plus(&mut self, t: T, by: u64) -> T {
        if self.terms.sort(t) == super::super::term::BOOL {
            return t;
        }
        let by = self.terms.bv(self.terms.width(t), by);
        self.terms.bin("bvadd", t, by)
    }
}
