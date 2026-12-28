//! What a promise to answer `within` some steps needs beyond an invariant: how late each place is
//! at most, and that some process can step while the answer is still to come.

use std::collections::BTreeMap;

use super::super::facts::{view, Arith, Atom, Fact, Order, Shape, Who, Word};
use super::super::saved::written::hidden;
use super::super::solver::{Halt, Verdict};
use super::super::steps::{System, LATE};
use super::super::term::{Memo, Set, Terms, Value, T};
use super::builtin::Known;
use super::Search;

/// The facts about the count at every place.
const MOST: usize = 6000;
/// How many steps more than any run took are tried where the limit itself is not a number.
const BEYOND: u64 = 3;
/// The combinations of places that are told apart.
const JOINT: usize = 2000;
/// The values of a word that a bound tells apart.
const VALUES: usize = 4;
/// How many steps one round of a loop may take, for a bound that a counter lowers.
const ROUND: u64 = 4;

/// The words that may say how much of the way is left, each with its term.
fn counters(system: &System<'_>, terms: &Terms) -> Vec<(Word, T, u32)> {
    let now = view(terms, &system.state);
    let mut out = Vec::new();
    let mut put = |word: Word, (t, shape): (T, Shape)| if let Shape::Int(width @ 2..=64, false) = shape { out.push((word, t, width)) };
    for (name, leaf) in now.globals.iter().filter(|(n, _)| !hidden(system, n) && !n.contains(".unwrap") && !n.contains(' ')) {
        put(Word::Global(name.clone()), *leaf);
    }
    for (k, slot) in now.slots.iter().enumerate() {
        for (name, leaf) in slot.locals.iter().filter(|(n, l)| !n.starts_with("__") && !n.contains(".unwrap") && !n.contains(' ') && l.0 != system.state.slots[k].index) {
            put(Word::Local(k, name.clone()), *leaf);
        }
    }
    out
}

/// What the runs showed at one combination of places: the count, and each counter.
type Seen = Vec<(u64, Vec<u64>)>;

/// Every combination of places, if there are few.
fn joint(system: &System<'_>) -> Vec<Vec<u64>> {
    let mut all: Vec<Vec<u64>> = vec![Vec::new()];
    for slot in &system.state.slots {
        let here = super::builtin::places(system, slot.set);
        if all.len() * here.len() > JOINT {
            return Vec::new();
        }
        all = all.iter().flat_map(|at| here.iter().map(move |k| at.iter().copied().chain([*k]).collect())).collect();
    }
    all
}

fn late(order: Order, to: Word) -> Atom {
    Atom::Compare(order, Word::Global(LATE.into()), to)
}

/// The count next to a counter that each round lowers or raises.
fn paced(seen: &Seen, k: usize, counter: &Word, width: u32) -> Vec<Atom> {
    let mut out = Vec::new();
    if seen.iter().all(|a| a.1[k] == seen[0].1[k]) {
        return out;
    }
    let wide = if width == 64 { counter.clone() } else { Word::Wide(Box::new(counter.clone()), 64) };
    for by in 1..=ROUND {
        let again = vec![wide.clone(); by as usize];
        let up: Option<Vec<u64>> = seen.iter().map(|(late, c)| c[k].checked_mul(by)?.checked_add(*late)).collect();
        if let Some(most) = up.and_then(|all| all.into_iter().max()) {
            let sum = Word::Sum([vec![Word::Global(LATE.into())], again.clone()].concat(), Vec::new());
            out.push(Atom::Compare(Order::Le, sum, Word::Number(most)));
        }
        let down: Option<Vec<i64>> = seen.iter().map(|(late, c)| i64::try_from(*late).ok()?.checked_sub_unsigned(c[k].checked_mul(by)?)).collect();
        if let Some(most) = down.and_then(|all| all.into_iter().max()).and_then(|n| u64::try_from(n).ok()) {
            let far = if by == 1 { wide.clone() } else { Word::Sum(again, Vec::new()) };
            out.push(late(Order::Le, Word::Op(Arith::Plus, Box::new(far), Box::new(Word::Number(most)))));
        }
    }
    out
}

impl Search<'_, '_> {
    /// Which combinations of places no run reaches, and at each of the others the few values of a word
    /// and bounds on the count, from what the runs show up to `limit`. The solver keeps the least that
    /// hold together.
    pub(super) fn timed(&mut self, limit: Option<u64>) -> Result<Vec<Fact>, Halt> {
        let system = self.system;
        let now = view(&self.terms, &system.state);
        let Some((count, _)) = now.globals.get(LATE).copied() else { return Ok(Vec::new()) };
        if system.state.slots.iter().any(|s| system.world.procs[s.set].symbolic) {
            return Ok(Vec::new());
        }
        let counters = counters(system, &self.terms);
        let mut seen: BTreeMap<Vec<u64>, Seen> = BTreeMap::new();
        let mut memo = Memo::new(self.terms.len());
        for state in self.reached.iter() {
            state.show(&mut memo);
            let mut word = |t| self.terms.word(t, &mut memo, &mut Value::zero);
            let at = system.state.slots.iter().map(|s| word(s.pc)).collect();
            seen.entry(at).or_default().push((word(count), counters.iter().map(|c| word(c.1)).collect()));
            self.meter.charge(memo.work())?;
        }
        let who: Vec<Who> = (0..system.state.slots.len()).map(Who::Slot).collect();
        let fact = |at: &[u64], rest: Vec<Atom>| {
            let places = at.iter().enumerate().map(|(role, at)| Atom::Here(role, *at, false));
            Fact::new(who.clone(), Vec::new(), places.chain(rest).collect())
        };
        let mut out: Vec<Fact> = joint(system).iter().filter(|at| !seen.contains_key(*at)).map(|at| fact(at, Vec::new())).collect();
        let (mut bounds, mut finer) = (Vec::new(), Vec::new());
        for (at, all) in &seen {
            let most = all.iter().map(|a| a.0).max().unwrap_or(0);
            let far = if most == 0 { 0 } else { limit.unwrap_or(most + BEYOND).min(most + 4 * BEYOND) };
            bounds.extend((most..=far).map(|n| fact(at, vec![late(Order::Le, Word::Number(n))])));
            for (k, (word, _, width)) in counters.iter().enumerate() {
                let mut values: BTreeMap<u64, u64> = BTreeMap::new();
                all.iter().for_each(|(late, c)| {
                    values.entry(c[k]).and_modify(|n| *n = (*n).max(*late)).or_insert(*late);
                });
                if values.len() <= VALUES {
                    let is = |order, v: u64| Atom::Compare(order, word.clone(), Word::Number(v));
                    bounds.push(fact(at, values.keys().map(|v| is(Order::Eq, *v)).collect()));
                    let less = values.iter().filter(|(_, late)| **late < most);
                    finer.extend(less.map(|(v, n)| fact(at, vec![is(Order::Ne, *v), late(Order::Le, Word::Number(*n))])));
                }
                if most > 0 {
                    finer.extend(paced(all, k, word, *width).into_iter().map(|atom| fact(at, vec![atom])));
                }
            }
        }
        out.append(&mut bounds);
        out.append(&mut finer);
        out.truncate(MOST);
        Ok(out)
    }

    /// Whether some process can step in every state in which the answer is still to come. Then no run
    /// ends there, and the count bounds how long it takes.
    pub(super) fn moves(&mut self, known: &Known<'_>) -> Result<bool, Halt> {
        let system = self.system;
        let state = system.state.clone();
        let Some((late, _)) = view(&self.terms, &state).globals.get(LATE).copied() else { return Ok(false) };
        let zero = self.terms.bv(64, 0);
        let met = self.terms.eq(late, zero);
        let mut given = vec![self.terms.not(met)];
        for stop in &system.stops {
            let steps: Vec<T> = stop.here.iter().copied().chain([stop.enabled]).collect();
            let steps = self.terms.and(&steps);
            given.push(self.terms.not(steps));
        }
        let roots = given.clone();
        given.extend(self.holds(&state, known, &roots)?);
        let mut z3 = self.solver()?;
        z3.reset()?;
        let mut declared = Set::default();
        self.assume(&mut z3, &given, &mut declared)?;
        let no = self.terms.bool(false);
        let verdict = self.refute(&mut z3, &[no], &mut declared);
        self.solvers.lock().unwrap().push(z3);
        match verdict {
            Ok(verdict) => Ok(verdict == Verdict::Unsat),
            Err(Halt::Work) => Ok(false),
            Err(halt) => Err(halt),
        }
    }
}
