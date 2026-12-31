//! What a promise to answer `within` some steps needs beyond an invariant: how late each place is
//! at most, and that some process can step while the answer is still to come.

use std::collections::BTreeMap;

use super::super::eval::Val;
use super::super::facts::{view, Arith, Atom, Fact, Order, Shape, Who, Word};
use super::super::saved::written::hidden;
use super::super::solver::{Halt, Verdict};
use super::super::steps::{System, LATE};
use super::super::term::{Memo, Set, Terms, Value, T};
use super::builtin::Known;
use super::Search;

/// The facts about the count at every place.
const MOST: usize = 8000;
/// How many steps more than any run took are tried where the limit itself is not a number.
const BEYOND: u64 = 3;
/// The combinations of places that are told apart.
const JOINT: usize = 2000;
/// The values of a word that a bound tells apart.
const VALUES: usize = 4;
/// How many steps one round of a loop may take, for a bound that a counter lowers.
const ROUND: u64 = 4;
const PARAM_ROUND: u64 = 6;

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

fn params(system: &System<'_>, terms: &Terms) -> Vec<(Word, T, u32)> {
    system
        .params
        .iter()
        .filter_map(|(name, t, _)| {
            if !matches!(system.world.constants.get(name), Some(Val::Int { signed: false, .. })) {
                return None;
            }
            let width = terms.width(*t);
            (2..=64).contains(&width).then(|| (Word::Param(name.clone()), *t, width))
        })
        .collect()
}

/// What the runs showed at one combination of places: the count, each counter, and each param.
type Seen = Vec<(u64, Vec<u64>, Vec<u64>)>;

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

fn widen64(word: &Word, width: u32) -> Word {
    if width == 64 { word.clone() } else { Word::Wide(Box::new(word.clone()), 64) }
}

fn repeated(word: &Word, by: u64) -> Word {
    if by == 1 { word.clone() } else { Word::Sum(vec![word.clone(); by as usize], Vec::new()) }
}

fn plus_off(word: Word, off: u64) -> Word {
    if off == 0 { word } else { Word::Op(Arith::Plus, Box::new(word), Box::new(Word::Number(off))) }
}

/// The count next to a counter that each round lowers or raises.
fn paced(seen: &Seen, k: usize, counter: &Word, width: u32, params: &[(Word, T, u32)], param_varies: bool) -> Vec<Atom> {
    let mut out = Vec::new();
    if seen.iter().all(|a| a.1[k] == seen[0].1[k]) {
        return out;
    }
    let wide = widen64(counter, width);
    if param_varies {
        for by in 1..=ROUND {
            let d_of = |(late, cs, _): &(u64, Vec<u64>, Vec<u64>)| i128::from(*late) - i128::from(cs[k]) * i128::from(by);
            if tight_upper(seen.iter().map(|r| (r.1[k], d_of(r)))).is_none() {
                continue;
            }
            let ok_params = (0..params.len()).all(|p_idx| {
                seen.iter().all(|r| r.2[p_idx] == seen[0].2[p_idx])
                    || tight_upper(seen.iter().map(|r| (r.2[p_idx], d_of(r)))).is_some()
            });
            if !ok_params {
                continue;
            }
            if let Some(d) = seen.iter().map(d_of).max().filter(|d| (0..=16).contains(d)) {
                out.push(late(Order::Le, plus_off(repeated(&wide, by), d as u64)));
                break;
            }
        }
        return out;
    }
    for by in 1..=ROUND {
        let again = vec![wide.clone(); by as usize];
        let up: Option<Vec<u64>> = seen.iter().map(|(late, c, _)| c[k].checked_mul(by)?.checked_add(*late)).collect();
        if let Some(most) = up.and_then(|all| all.into_iter().max()) {
            let sum = Word::Sum([vec![Word::Global(LATE.into())], again.clone()].concat(), Vec::new());
            out.push(Atom::Compare(Order::Le, sum, Word::Number(most)));
        }
        let down: Option<Vec<i64>> = seen.iter().map(|(late, c, _)| i64::try_from(*late).ok()?.checked_sub_unsigned(c[k].checked_mul(by)?)).collect();
        if let Some(most) = down.and_then(|all| all.into_iter().max()).and_then(|n| u64::try_from(n).ok()) {
            let far = if by == 1 { wide.clone() } else { Word::Sum(again, Vec::new()) };
            out.push(late(Order::Le, plus_off(far, most)));
        }
    }
    out
}

fn tight_upper(pairs: impl Iterator<Item = (u64, i128)> + Clone) -> Option<i128> {
    let x_min = pairs.clone().map(|(x, _)| x).min()?;
    let x_max = pairs.clone().map(|(x, _)| x).max()?;
    if x_min == x_max {
        return None;
    }
    let mid = x_min + (x_max - x_min) / 2;
    let max_lo = pairs.clone().filter(|(x, _)| *x <= mid).map(|(_, d)| d).max()?;
    let max_hi = pairs.clone().filter(|(x, _)| *x > mid).map(|(_, d)| d).max()?;
    (max_hi <= max_lo).then(|| max_lo.max(max_hi))
}

/// Bounds tying counters and the step count to varying unsigned parameters.
fn paced_params(seen: &Seen, counters: &[(Word, T, u32)], params: &[(Word, T, u32)], most: u64) -> (Vec<Atom>, Vec<Atom>) {
    let mut rels = Vec::new();
    let mut paces = Vec::new();
    if seen.is_empty() {
        return (rels, paces);
    }
    for (p_idx, (p_word, _, p_width)) in params.iter().enumerate() {
        let p_wide = widen64(p_word, *p_width);
        for (k, (c_word, _, c_width)) in counters.iter().enumerate() {
            let (c_cmp, p_cmp) = if c_width == p_width {
                (c_word.clone(), p_word.clone())
            } else {
                (widen64(c_word, *c_width), p_wide.clone())
            };
            let eq = seen.iter().all(|(_, cs, ps)| cs[k] == ps[p_idx]);
            if eq {
                rels.push(Atom::Compare(Order::Eq, c_cmp, p_cmp));
                continue;
            }
            if seen.iter().all(|(_, cs, ps)| cs[k] < ps[p_idx]) {
                rels.push(Atom::Compare(Order::Lt, c_cmp.clone(), p_cmp.clone()));
                rels.push(Atom::Compare(Order::Le, c_cmp, p_cmp));
            } else if seen.iter().all(|(_, cs, ps)| cs[k] <= ps[p_idx]) {
                rels.push(Atom::Compare(Order::Le, c_cmp, p_cmp));
            } else if seen.iter().all(|(_, cs, ps)| cs[k] > ps[p_idx]) {
                rels.push(Atom::Compare(Order::Gt, c_cmp, p_cmp));
            } else if seen.iter().all(|(_, cs, ps)| cs[k] >= ps[p_idx]) {
                rels.push(Atom::Compare(Order::Ge, c_cmp, p_cmp));
            }
        }
        let p_varies = seen.iter().any(|r| r.2[p_idx] != seen[0].2[p_idx]);
        if most == 0 || !p_varies {
            continue;
        }
        for by in 1..=PARAM_ROUND {
            let d = tight_upper(seen.iter().map(|(late, _, ps)| (ps[p_idx], i128::from(*late) - i128::from(ps[p_idx]) * i128::from(by))));
            if let Some(d) = d {
                if (0..=16).contains(&d) {
                    paces.push(late(Order::Le, plus_off(repeated(&p_wide, by), d as u64)));
                    break;
                } else if (-16..0).contains(&d) {
                    let shift = (-d) as u64;
                    let lhs = Word::Op(Arith::Plus, Box::new(Word::Global(LATE.into())), Box::new(Word::Number(shift)));
                    paces.push(Atom::Compare(Order::Le, lhs, repeated(&p_wide, by)));
                    break;
                }
            }
        }
        for (k, (c_word, _, c_width)) in counters.iter().enumerate() {
            if seen.iter().all(|r| r.1[k] == seen[0].1[k]) {
                continue;
            }
            let c_wide = widen64(c_word, *c_width);
            for by in 1..=PARAM_ROUND {
                let d_of = |(late, cs, ps): &(u64, Vec<u64>, Vec<u64>)| {
                    i128::from(*late) + i128::from(cs[k]) * i128::from(by) - i128::from(ps[p_idx]) * i128::from(by)
                };
                let by_p = tight_upper(seen.iter().map(|r| (r.2[p_idx], d_of(r))));
                let by_c = tight_upper(seen.iter().map(|r| (r.1[k], d_of(r))));
                if let (Some(dp), Some(dc)) = (by_p, by_c) {
                    let d = dp.max(dc);
                    if (0..=16).contains(&d) {
                        let lhs = Word::Sum([vec![Word::Global(LATE.into())], vec![c_wide.clone(); by as usize]].concat(), Vec::new());
                        paces.push(Atom::Compare(Order::Le, lhs, plus_off(repeated(&p_wide, by), d as u64)));
                        break;
                    }
                }
            }
        }
    }
    (rels, paces)
}

/// Bounds tying the step count to sums of two varying counters (for two-process loops).
fn paced_pairs(seen: &Seen, counters: &[(Word, T, u32)], params: &[(Word, T, u32)]) -> Vec<Atom> {
    let mut out = Vec::new();
    if seen.is_empty() {
        return out;
    }
    let varying: Vec<usize> = (0..counters.len())
        .filter(|&k| seen.iter().any(|r| r.1[k] != seen[0].1[k]))
        .take(4)
        .collect();
    for (i, &k1) in varying.iter().enumerate() {
        let c1 = widen64(&counters[k1].0, counters[k1].2);
        for &k2 in &varying[i + 1..] {
            let c2 = widen64(&counters[k2].0, counters[k2].2);
            for by in 1..=4u64 {
                let d_of = |(late, cs, _): &(u64, Vec<u64>, Vec<u64>)| {
                    let s = cs[k1].saturating_add(cs[k2]);
                    i128::from(*late) - i128::from(by) * i128::from(s)
                };
                let down = tight_upper(seen.iter().map(|r| (r.1[k1].saturating_add(r.1[k2]), d_of(r))));
                let ok_params = (0..params.len()).all(|p_idx| {
                    seen.iter().all(|r| r.2[p_idx] == seen[0].2[p_idx])
                        || tight_upper(seen.iter().map(|r| (r.2[p_idx], d_of(r)))).is_some()
                });
                if let (Some(d), true) = (down.filter(|d| (0..=16).contains(d)), ok_params) {
                    let mut sum_words = vec![c1.clone(); by as usize];
                    sum_words.extend(vec![c2.clone(); by as usize]);
                    out.push(late(Order::Le, plus_off(Word::Sum(sum_words, Vec::new()), d as u64)));
                    break;
                }
            }
            for (p_idx, (p_word, _, p_width)) in params.iter().enumerate() {
                if !seen.iter().any(|r| r.2[p_idx] != seen[0].2[p_idx]) {
                    continue;
                }
                let p_wide = widen64(p_word, *p_width);
                for by in 1..=4u64 {
                    let d_of = |(late, cs, ps): &(u64, Vec<u64>, Vec<u64>)| {
                        i128::from(*late)
                            + i128::from(by) * (i128::from(cs[k1]) + i128::from(cs[k2]))
                            - i128::from(2 * by) * i128::from(ps[p_idx])
                    };
                    let by_p = tight_upper(seen.iter().map(|r| (r.2[p_idx], d_of(r))));
                    let by_s = tight_upper(seen.iter().map(|r| (r.1[k1].saturating_add(r.1[k2]), d_of(r))));
                    if let (Some(dp), Some(ds)) = (by_p, by_s) {
                        let d = dp.max(ds);
                        if (0..=16).contains(&d) {
                            let mut lhs_words = vec![Word::Global(LATE.into())];
                            lhs_words.extend(vec![c1.clone(); by as usize]);
                            lhs_words.extend(vec![c2.clone(); by as usize]);
                            out.push(Atom::Compare(Order::Le, Word::Sum(lhs_words, Vec::new()), plus_off(repeated(&p_wide, 2 * by), d as u64)));
                            break;
                        }
                    }
                }
            }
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
        let params = params(system, &self.terms);
        let mut seen: BTreeMap<Vec<u64>, Seen> = BTreeMap::new();
        let mut memo = Memo::new(self.terms.len());
        for state in self.reached.iter() {
            state.show(&mut memo);
            let mut word = |t| self.terms.word(t, &mut memo, &mut Value::zero);
            let at = system.state.slots.iter().map(|s| word(s.pc)).collect();
            seen.entry(at).or_default().push((
                word(count),
                counters.iter().map(|c| word(c.1)).collect(),
                params.iter().map(|p| word(p.1)).collect(),
            ));
            self.meter.charge(memo.work())?;
        }
        let who: Vec<Who> = (0..system.state.slots.len()).map(Who::Slot).collect();
        let fact = |at: &[u64], rest: Vec<Atom>| {
            let places = at.iter().enumerate().map(|(role, at)| Atom::Here(role, *at, false));
            Fact::new(who.clone(), Vec::new(), places.chain(rest).collect())
        };
        let mut out: Vec<Fact> = joint(system).iter().filter(|at| !seen.contains_key(*at)).map(|at| fact(at, Vec::new())).collect();
        let (mut param_facts, mut bounds, mut finer) = (Vec::new(), Vec::new(), Vec::new());
        for (at, all) in &seen {
            let most = all.iter().map(|a| a.0).max().unwrap_or(0);
            let (rels, paces) = paced_params(all, &counters, &params, most);
            param_facts.extend(rels.into_iter().map(|atom| fact(at, vec![atom])));
            param_facts.extend(paces.into_iter().map(|atom| fact(at, vec![atom])));
            if most > 0 {
                param_facts.extend(paced_pairs(all, &counters, &params).into_iter().map(|atom| fact(at, vec![atom])));
            }
            let param_varies = (0..params.len()).any(|p_idx| all.iter().any(|r| r.2[p_idx] != all[0].2[p_idx]));
            if most == 0 || !param_varies {
                let far = if most == 0 { 0 } else { limit.unwrap_or(most + BEYOND).min(most + 4 * BEYOND) };
                bounds.extend((most..=far).map(|n| fact(at, vec![late(Order::Le, Word::Number(n))])));
            }
            for (k, (word, _, width)) in counters.iter().enumerate() {
                let mut values: BTreeMap<u64, u64> = BTreeMap::new();
                all.iter().for_each(|(late, c, _)| {
                    values.entry(c[k]).and_modify(|n| *n = (*n).max(*late)).or_insert(*late);
                });
                if param_varies {
                    if values.len() == 1 {
                        let v = *values.keys().next().unwrap();
                        bounds.push(fact(at, vec![Atom::Compare(Order::Eq, word.clone(), Word::Number(v))]));
                    }
                } else if values.len() <= VALUES {
                    let is = |order, v: u64| Atom::Compare(order, word.clone(), Word::Number(v));
                    bounds.push(fact(at, values.keys().map(|v| is(Order::Eq, *v)).collect()));
                    let less = values.iter().filter(|(_, late)| **late < most);
                    finer.extend(less.map(|(v, n)| fact(at, vec![is(Order::Ne, *v), late(Order::Le, Word::Number(*n))])));
                }
                if most > 0 {
                    finer.extend(paced(all, k, word, *width, &params, param_varies).into_iter().map(|atom| fact(at, vec![atom])));
                }
            }
        }
        out.append(&mut param_facts);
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
