//! Shows that an overflow is reachable when only a run of billions of steps gets there.
//!
//! One process repeats a loop while the others stay where they start, or several take turns. Each round
//! adds the same amounts to the same words, so round `k` starts from a state that is linear in `k`. The
//! solver confirms that every round leads to the next one unless it overflows, and that some round does.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::Arc;

use super::super::eval::{Kind, State};
use super::super::facts::{view, Row};
use super::super::solver::{Halt, Verdict};
use super::super::term::{Env, Scalar, Set, Sort, Value, BOOL, T};
use super::{Gap, Search};

const STEPS: usize = 700;
/// The steps of a run in which processes take turns.
const TOGETHER: usize = 900;
/// Constants to try for the values a step draws.
const DRAWS: u64 = 3;

/// How many rounds are put to the solver.
const TRIES: usize = 24;

/// Which processes move.
#[derive(Clone, Copy, PartialEq)]
enum Movers {
    One(usize),
    /// Each goes on until it cannot, or until it only comes back to what was before. Then the next one does.
    Turns,
}

/// A round that was put to the solver in vain: where in the run it began, how many steps it had, and what it added.
struct Failed {
    start: usize,
    length: usize,
    delta: Vec<Value>,
}

fn scaled(by: &Value, times: u64, mask: u64) -> Value {
    match by {
        Value::Word(w) => Value::Word(w.wrapping_mul(times) & mask),
        Value::Int(i) => Value::Int(i.wrapping_mul(i128::from(times))),
        _ => plain(Value::Words(
            Arc::new(parts(by).0.into_iter().map(|(k, w)| (k, w.wrapping_mul(times) & mask)).collect()),
            0,
        )),
    }
}

/// One step of the run: which transition, from which values, and what it drew.
struct Taken {
    step: usize,
    from: Vec<Value>,
    drew: Vec<(T, u64)>,
}

impl Taken {
    /// Whether it is the same step with the same draws, from whatever values.
    fn repeats(&self, other: &Taken) -> bool {
        self.step == other.step && self.drew == other.drew
    }
}

/// The parts of a value by index, where a word has one, and what an array holds elsewhere.
fn parts(v: &Value) -> (BTreeMap<u64, u64>, u64) {
    match v {
        Value::Word(w) => (BTreeMap::from([(0, *w)]), 0),
        Value::Int(i) => (BTreeMap::from([(0, *i as u64)]), 0),
        Value::Words(all, rest) => (all.iter().filter(|(_, w)| *w != rest).map(|(k, w)| (*k, *w)).collect(), *rest),
        Value::Table(_, rest) => (BTreeMap::new(), *rest),
    }
}

/// `v` with each part changed by `by` at its index.
fn changed(v: &Value, by: &Value, mask: u64, change: impl Fn(u64, u64) -> u64) -> Value {
    let ((base, rest), (more, _)) = (parts(v), parts(by));
    let part = |at: &u64| change(base.get(at).copied().unwrap_or(rest), more.get(at).copied().unwrap_or(0)) & mask;
    match v {
        Value::Word(_) => Value::Word(part(&0)),
        _ => plain(Value::Words(Arc::new(base.keys().chain(more.keys()).map(|k| (*k, part(k))).collect()), rest)),
    }
}

/// How far `b` is from `a`, or nothing if arrays differ where no step wrote.
fn grown(a: &Value, b: &Value, mask: u64) -> Option<Value> {
    if let (Value::Word(a), Value::Word(b)) = (a, b) {
        return Some(Value::Word(b.wrapping_sub(*a) & mask));
    }
    if matches!(a, Value::Words(..)) && a == b {
        return Some(Value::Words(Arc::default(), 0));
    }
    let ((from, rest), (to, other)) = (parts(a), parts(b));
    let part = |k: &u64| to.get(k).copied().unwrap_or(other).wrapping_sub(from.get(k).copied().unwrap_or(rest)) & mask;
    match (a, b) {
        (Value::Word(_), Value::Word(_)) => Some(Value::Word(part(&0))),
        _ if rest != other => None,
        _ => Some(plain(Value::Words(Arc::new(from.keys().chain(to.keys()).map(|k| (*k, part(k))).collect()), 0))),
    }
}

/// An array that lists only what differs from the rest of it.
fn plain(v: Value) -> Value {
    let Value::Words(_, rest) = v else { return v };
    Value::Words(Arc::new(parts(&v).0), rest)
}

fn still(by: &Value) -> bool {
    if let Value::Word(w) = by {
        return *w == 0;
    }
    parts(by).0.values().all(|w| *w == 0)
}

impl Search<'_, '_> {
    /// The words and arrays of a state. Mailboxes are tracked separately so pumping skips any
    /// transition that reads or modifies a mailbox.
    fn followed(&self, state: &State) -> Option<Vec<T>> {
        let seen = view(&self.terms, state);
        let mut out: Vec<T> = seen.whole().values().map(|l| l.0).collect();
        out.extend(seen.globals.values().map(|l| l.0));
        for (slot, shown) in state.slots.iter().zip(&seen.slots) {
            out.push(slot.pc);
            out.extend(shown.locals.values().map(|l| l.0));
            out.extend(shown.arrays.values().filter_map(Row::whole));
        }
        Some(out)
    }

    fn is_weak_const(&self, c: T) -> bool {
        self.terms.name_of(c).is_some_and(|n| n.starts_with("some value of ") || n == "the cas succeeds")
    }

    pub(super) fn pumped(&mut self) -> Result<Option<Gap>, Halt> {
        let system = self.system;
        if system.start_drawn || system.start_sites.iter().any(|s| s.kind.ends()) || !system.transitions.iter().any(|t| !t.drawn && t.sites.iter().any(|s| s.kind == Kind::Overflow)) {
            return Ok(None);
        }
        let mut firsts: BTreeMap<usize, usize> = BTreeMap::new();
        for t in &system.transitions {
            firsts.entry(system.state.slots[t.slot].set).or_insert(t.slot);
        }
        let several = system.transitions.iter().map(|t| t.slot).collect::<BTreeSet<_>>().len() > 1;
        for movers in firsts.into_values().map(Movers::One).chain(several.then_some(Movers::Turns)) {
            if let Some(gap) = self.pump(movers)? {
                return Ok(Some(gap));
            }
        }
        Ok(None)
    }

    fn pump(&mut self, movers: Movers) -> Result<Option<Gap>, Halt> {
        let system = self.system;
        let (Some(vars), Some(first)) = (self.followed(&system.state), self.followed(&system.init)) else { return Ok(None) };
        let now_maps = view(&self.terms, &system.state).maps;
        let map_consts: Set = now_maps.values().copied().collect();
        let has_weak = !system.world.weak.is_empty();
        let mut nexts: BTreeMap<usize, Vec<T>> = BTreeMap::new();
        for (k, t) in system.transitions.iter().enumerate().filter(|(_, t)| matches!(movers, Movers::Turns) || movers == Movers::One(t.slot)) {
            if t.drawn {
                continue;
            }
            if !map_consts.is_empty() && view(&self.terms, &t.next).maps != now_maps {
                continue;
            }
            let Some(next) = self.followed(&t.next) else { return Ok(None) };
            if next.len() != vars.len() {
                return Ok(None);
            }
            if !map_consts.is_empty() || has_weak {
                let mut roots = t.when.clone();
                roots.extend(t.sites.iter().map(|s| s.when));
                roots.extend(&next);
                let consts = self.terms.constants(&roots);
                if (!map_consts.is_empty() && consts.iter().any(|c| map_consts.contains(c)))
                    || (has_weak && consts.iter().any(|&c| self.is_weak_const(c)))
                {
                    continue;
                }
            }
            nexts.insert(k, next);
        }
        if nexts.is_empty() {
            return Ok(None);
        }
        let mut fixed = Env::default();
        for (_, t, given) in &system.params {
            let Some(v) = given else { return Ok(None) };
            fixed.insert(*t, Value::Word(*v));
        }
        let mut zero = Value::zero;
        let mut counts: BTreeMap<usize, u64> = BTreeMap::new();
        for s in &system.state.slots {
            let shape = &system.world.procs[s.set];
            if shape.symbolic {
                let (lo, hi) = (self.terms.word(shape.lo, &mut fixed, &mut zero), self.terms.word(shape.hi, &mut fixed, &mut zero));
                let k = counts.entry(s.set).or_default();
                fixed.insert(s.index, Value::Word(lo.wrapping_add(*k)));
                fixed.insert(s.exists, Value::Word(u64::from(lo.wrapping_add(*k) < hi)));
                *k += 1;
            }
        }
        let mut memo = fixed.clone();
        let mut now: Vec<Value> = first.iter().map(|t| plain(self.terms.value(*t, &mut memo, &mut zero))).collect();
        let mut run: Vec<Taken> = Vec::new();
        let slots = system.state.slots.len();
        let (mut most, mut mover) = match movers {
            Movers::One(slot) => (STEPS, slot),
            Movers::Turns => (TOGETHER, 0),
        };
        // Where each state of a run of one process first was, by its hash.
        let mut first_at: HashMap<u64, usize> = HashMap::new();
        let mut tries = TRIES;
        let mut failed: Vec<Failed> = Vec::new();
        // For how many steps up to the last one the run has done what it did this many steps earlier.
        let mut repeated = vec![0usize; most + 1];
        while run.len() < most {
            let mut env = fixed.clone();
            env.extend(vars.iter().zip(&now).map(|(t, v)| (*t, v.clone())));
            let mut found = None;
            let turns = if movers == Movers::Turns { slots } else { 1 };
            'moves: for (slot, draw) in (0..turns).flat_map(|k| (0..DRAWS).map(move |draw| ((mover + k) % slots, draw))) {
                for (k, next) in nexts.iter().filter(|(k, _)| system.transitions[**k].slot == slot) {
                    let t = &system.transitions[*k];
                    let mut here = env.clone();
                    let mut pick = |sort: Sort| match sort {
                        Sort::Scalar(Scalar::Int) => Value::Int(i128::from(draw)),
                        Sort::Scalar(_) => Value::Word(draw),
                        _ => Value::zero(sort),
                    };
                    let runs = t.when.iter().all(|w| self.terms.word(*w, &mut here, &mut pick) == 1)
                        && !t.sites.iter().any(|s| s.kind.ends() && self.terms.word(s.when, &mut here, &mut pick) == 1);
                    if runs {
                        let after: Vec<Value> = next.iter().map(|t| plain(self.terms.value(*t, &mut here, &mut pick))).collect();
                        if movers == Movers::Turns && (after == now || run.iter().any(|t| t.from == after)) {
                            continue;
                        }
                        let drew = here.iter().filter(|(t, v)| self.terms.is_constant(**t) && !env.contains_key(t) && matches!(v, Value::Word(_)));
                        let mut drew: Vec<(T, u64)> = drew.map(|(t, v)| (*t, v.word())).collect();
                        drew.sort_unstable();
                        found = Some((Taken { step: *k, from: now.clone(), drew }, after, slot));
                        break 'moves;
                    }
                }
            }
            let Some((taken, after, slot)) = found else { return Ok(None) };
            mover = slot;
            for back in 1..=run.len() {
                repeated[back] = if run[run.len() - back].repeats(&taken) { repeated[back] + 1 } else { 0 };
            }
            run.push(taken);
            now = after;
            if movers != Movers::Turns && most == STEPS {
                // Each step follows from the state alone, so from a state that was there before the run goes in a circle,
                // and no word grows any more. Some laps show all rounds that began before it.
                let hash = std::hash::BuildHasher::hash_one(first_at.hasher(), &run[run.len() - 1].from);
                let at = *first_at.entry(hash).or_insert(run.len() - 1);
                if at < run.len() - 1 && run[at].from == run[run.len() - 1].from {
                    most = most.min(run.len() + 2 * (run.len() - 1 - at));
                }
            }
            for start in (run.len().div_ceil(2)..run.len()).rev() {
                let length = run.len() - start;
                // Part of a round can look like one, such as the turns of a loop inside it.
                if tries > 0 && repeated[length] >= length && self.steady(&run[start - length..], length, &now, &vars) {
                    let Some(delta) = (0..vars.len())
                        .map(|v| grown(&run[start].from[v], &now[v], self.mask(vars[v])))
                        .collect::<Option<Vec<Value>>>()
                    else {
                        continue;
                    };
                    // One that is an earlier one some times over fails as that did.
                    let seen = failed.iter().any(|it| {
                        length.is_multiple_of(it.length)
                            && repeated[it.length] >= length - it.length
                            && (0..it.length).all(|k| run[start + k].repeats(&run[it.start + k]))
                            && (0..vars.len()).all(|v| scaled(&it.delta[v], (length / it.length) as u64, self.mask(vars[v])) == delta[v])
                    });
                    if seen {
                        continue;
                    }
                    tries -= 1;
                    if let Some(gap) = self.confirm(start, &run[start..], &run[start - length..start], &vars, &nexts, &fixed)? {
                        return Ok(Some(gap));
                    }
                    if tries == 0 {
                        return Ok(None);
                    }
                    failed.push(Failed { start, length, delta });
                }
            }
        }
        Ok(None)
    }

    /// Whether the last two rounds changed every word by the same amount.
    fn steady(&self, rounds: &[Taken], length: usize, now: &[Value], vars: &[T]) -> bool {
        let at = |k: usize| rounds.get(k).map_or(now, |t| t.from.as_slice());
        let gap = |v: usize, a: usize| grown(&at(a)[v], &at(a + length)[v], self.mask(vars[v]));
        let mut grows = false;
        (0..vars.len()).all(|v| {
            let (Some(a), Some(b)) = (gap(v, 0), gap(v, length)) else { return false };
            grows |= !still(&a);
            a == b
        }) && grows
    }

    fn mask(&self, t: T) -> u64 {
        match self.terms.sort(t) {
            Sort::Scalar(Scalar::Bv(w)) | Sort::Array(Scalar::Bv(w)) if w < 64 => (1 << w) - 1,
            Sort::Scalar(Scalar::Bool) | Sort::Array(Scalar::Bool) => 1,
            _ => u64::MAX,
        }
    }

    /// The number of whole rounds before the first overflow and its line. The first round, the last
    /// whole one and the one that overflows are worked out with exact values, step by step.
    fn ends(&self, round: &[Taken], grows: &[Vec<Value>], vars: &[T], nexts: &BTreeMap<usize, Vec<T>>, fixed: &Env) -> Option<(u64, u32)> {
        let at = |n: usize, v: usize, k: u64| changed(&round[n].from[v], &grows[n][v], self.mask(vars[v]), |base, by| base.wrapping_add(by.wrapping_mul(k)));
        let mut rounds = BTreeSet::from([0]);
        for (n, v) in (0..round.len()).flat_map(|n| (0..vars.len()).map(move |v| (n, v))) {
            let ((base, rest), most) = (parts(&round[n].from[v]), self.mask(vars[v]));
            for (k, by) in parts(&grows[n][v]).0.into_iter().filter(|(_, by)| *by != 0) {
                let from = base.get(&k).copied().unwrap_or(rest);
                for last in [(most - from) / by, (most / 2).saturating_sub(from) / by, from / (most - by).saturating_add(1)] {
                    rounds.extend([last.saturating_sub(1), last, last.saturating_add(1)]);
                }
            }
        }
        for k in rounds {
            for (n, taken) in round.iter().enumerate() {
                let mut env = fixed.clone();
                env.extend((0..vars.len()).map(|v| (vars[v], at(n, v, k))));
                env.extend(taken.drew.iter().map(|(t, v)| (*t, Value::Word(*v))));
                let mut unknown = false;
                let mut pick = |sort: Sort| {
                    unknown = true;
                    Value::zero(sort)
                };
                let step = &self.system.transitions[taken.step];
                let runs = step.when.iter().all(|t| self.terms.word(*t, &mut env, &mut pick) == 1);
                let hit = step.sites.iter().find(|s| s.kind.ends() && self.terms.word(s.when, &mut env, &mut pick) == 1);
                let hit = hit.map(|s| (s.kind, s.line));
                let next = |v: usize| if n + 1 == round.len() { at(0, v, k.wrapping_add(1)) } else { at(n + 1, v, k) };
                let leads = hit.is_some() || (0..vars.len()).all(|v| plain(self.terms.value(nexts[&taken.step][v], &mut env, &mut pick)) == next(v));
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
        let k = self.terms.fresh("the round", Sort::Scalar(Scalar::Bv(64)));
        let any = self.terms.fresh("any index", Sort::Scalar(Scalar::Bv(64)));
        let grows = |(at, was): (&Taken, &Taken)| -> Option<Vec<Value>> { (0..vars.len()).map(|v| grown(&was.from[v], &at.from[v], self.mask(vars[v]))).collect() };
        let Some(grows) = round.iter().zip(before).map(grows).collect::<Option<Vec<Vec<Value>>>>() else { return Ok(None) };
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
            // An array is what it holds, so the solver sees only the words read from it.
            let mut held = HashMap::new();
            for (v, var) in vars.iter().enumerate() {
                let here = self.linear(*var, &taken.from[v], &grows[n][v], k);
                if self.terms.is_array(*var) {
                    held.insert(*var, here);
                } else {
                    given.push(self.terms.eq(*var, here));
                }
            }
            let mut leads: Vec<T> = step.when.iter().map(|t| self.terms.moved(*t, &mut held)).collect();
            for (v, var) in vars.iter().enumerate() {
                let there = if wrapped { changed(&round[after].from[v], &grows[after][v], self.mask(*var), u64::wrapping_add) } else { round[after].from[v].clone() };
                let there = self.linear(*var, &there, &grows[after][v], k);
                let next = self.terms.moved(nexts[&taken.step][v], &mut held);
                let (next, there) = if self.terms.is_array(*var) { (self.terms.select(next, any), self.terms.select(there, any)) } else { (next, there) };
                leads.push(self.terms.eq(next, there));
            }
            let mut goes = vec![self.terms.and(&leads)];
            let mut calm = Vec::new();
            let mut over = Vec::new();
            for site in &step.sites {
                let when = self.terms.moved(site.when, &mut held);
                match site.kind {
                    Kind::Overflow => over.push((site.line, when)),
                    Kind::Panic => calm.push(self.terms.not(when)),
                    Kind::Ghost | Kind::Unread => {}
                }
            }
            goes.extend(over.iter().map(|o| o.1));
            z3.reset()?;
            let mut declared = Set::default();
            self.assume(&mut z3, &given, &mut declared)?;
            for (line, when) in over {
                if hit.is_some_and(|before| before <= line) {
                    continue;
                }
                let safe = self.terms.not(when);
                if self.refute(&mut z3, &[safe], &mut declared)? == Verdict::Sat {
                    hit = Some(line);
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
        let Some((times, line)) = self.ends(round, &grows, vars, nexts, fixed) else { return Ok(None) };
        let of = |t: &Taken| (system.state.slots[system.transitions[t.step].slot].set, &system.transitions[t.step]);
        let mut lines: Vec<u32> = round.iter().map(|t| system.locations[of(t).0][of(t).1.from].line).filter(|l| *l > 0).collect();
        lines.dedup();
        let lines: Vec<String> = lines.iter().map(u32::to_string).collect();
        let movers: BTreeSet<usize> = round.iter().map(|t| of(t).1.slot).collect();
        let mut names: Vec<String> = round.iter().map(|t| format!("`{}`", system.world.procs[of(t).0].name)).collect();
        names.sort_unstable();
        names.dedup();
        let who = match (movers.len(), names.len()) {
            (1, _) => format!("one {} repeating", names[0]),
            (many, 1) => format!("{many} of {} taking turns at", names[0]),
            _ => format!("{} taking turns at", names.join(" and ")),
        };
        Ok(Some(Gap {
            line: Some(line),
            kind: Some(Kind::Overflow),
            real: true,
            pumped: true,
            sure: false,
            reason: format!(
                "after {prefix} steps, {who} lines {} {times} times overflows here. No run was taken that far: the solver shows that each round leads to the next, and the first and last rounds were worked out exactly",
                lines.join(", ")
            ),
            example: None,
            values: Vec::new(),
        }))
    }

    fn is(&mut self, t: T, v: u64) -> T {
        if self.terms.sort(t) == BOOL {
            return if v == 1 { t } else { self.terms.not(t) };
        }
        let w = self.terms.width(t);
        let v = self.terms.bv(w, v);
        self.terms.eq(t, v)
    }

    /// `base + by * k` in the sort of `var`, for each part of an array.
    fn linear(&mut self, var: T, base: &Value, by: &Value, k: T) -> T {
        let ((from, rest), (more, _)) = (parts(base), parts(by));
        let of = |at: &u64| (from.get(at).copied().unwrap_or(rest), more.get(at).copied().unwrap_or(0));
        let elem = match self.terms.sort(var) {
            Sort::Scalar(elem) => {
                let (base, by) = of(&0);
                return self.line(elem, base, by, k);
            }
            Sort::Array(elem) | Sort::Map(elem) => elem,
        };
        let rest = self.line(elem, rest, 0, k);
        let mut out = self.terms.constant_array(rest);
        for at in from.keys().chain(more.keys()).collect::<BTreeSet<_>>() {
            let (base, by) = of(at);
            let (at, word) = (self.terms.bv(64, *at), self.line(elem, base, by, k));
            out = self.terms.store(out, at, word);
        }
        out
    }

    /// `base + by * k`. A Boolean never grows, so a round that changes one is not the last.
    fn line(&mut self, elem: Scalar, base: u64, by: u64, k: T) -> T {
        if elem == Scalar::Int {
            let (base, by) = (self.terms.int(i128::from(base)), self.terms.int(i128::from(by)));
            let k = self.terms.bv_to_int(k, false);
            let more = self.terms.int_bin("*", k, by);
            return self.terms.int_bin("+", base, more);
        }
        let Scalar::Bv(w) = elem else { return self.terms.bool(base == 1) };
        let (base, by) = (self.terms.bv(w, base), self.terms.bv(w, by));
        let k = self.terms.resize(k, w, false);
        let more = self.terms.bin("bvmul", k, by);
        self.terms.bin("bvadd", base, more)
    }
}

#[cfg(test)]
mod tests {
    use super::{changed, grown, plain, Value};
    use std::sync::Arc;

    #[test]
    fn an_array_grows_where_its_words_do() {
        let of = |all: &[(u64, u64)], rest| plain(Value::Words(Arc::new(all.iter().copied().collect()), rest));
        let (a, b) = (of(&[(1, 5), (2, 7)], 7), of(&[(1, 5), (3, 9)], 7));
        let by = grown(&a, &b, 255).unwrap();
        assert_eq!(by, of(&[(3, 2)], 0));
        assert_eq!(changed(&b, &by, 255, u64::wrapping_add), of(&[(1, 5), (3, 11)], 7));
        assert_eq!(grown(&a, &of(&[], 8), 255), None);
    }
}
