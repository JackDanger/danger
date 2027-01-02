//! Searches small instances of the program for a real run that reaches a state.

use std::collections::{BTreeMap, HashMap, HashSet, VecDeque};
use std::sync::Arc;
use std::time::Instant;

use super::super::eval::Val;
use super::super::facts::{reads, unknown, view, Row, View};
use super::super::solver::{number, Halt, Meter, Solver, Verdict};
use super::super::steps::{System, Transition};
use super::super::term::{Env, Known as _, Memo, Scalar, Set, Sort, Terms, Value, T};
use super::stuck;
use super::written::Names;

const STATES: usize = 6000;
/// How often a step that draws a value is taken from one state.
const DRAWS: usize = 6;
/// The elements that [`Terms::value`] computes exactly.
const EXACT: u64 = 64;
const BMC_MAX_DEPTH: usize = 30;
const BMC_MILESTONES: [usize; 5] = [0, 6, 12, 20, 30];
const BMC_MAX_STEPS: usize = 512;
const BMC_TOTAL_WORK: u64 = 10_000_000;
const BMC_STEP_WORK: u64 = 4_000_000;

/// The steps of a run and the state it ends in.
#[derive(Clone, Debug)]
pub struct Run {
    /// The value of each param.
    pub values: Vec<(String, u64)>,
    pub steps: Vec<String>,
    /// The process that takes each step.
    pub movers: Vec<String>,
    pub ends: Vec<String>,
}

impl Run {
    pub fn text(&self) -> String {
        let mut out = Vec::new();
        if !self.values.is_empty() {
            let values: Vec<String> = self.values.iter().map(|(n, v)| format!("{n} = {v}")).collect();
            out.push(format!("    with {}", values.join(", ")));
        }
        out.extend(self.steps.iter().enumerate().map(|(n, s)| format!("    {:>3}. {s}", n + 1)));
        out.push(format!("    reaches\n        {}", self.ends.join("\n        ")));
        out.join("\n")
    }
}

struct Node {
    state: Vec<Option<Value>>,
    from: Option<(usize, usize)>,
}

/// The leaves of `state`, which is `v`, in the order of `like`.
pub fn leaves(like: &View, v: &View, state: &super::super::eval::State) -> Vec<Option<T>> {
    let mut out: Vec<Option<T>> = Vec::new();
    out.extend(like.globals.keys().map(|k| v.globals.get(k).map(|l| l.0)));
    let whole = v.whole();
    out.extend(like.whole().keys().map(|k| whole.get(k).map(|l| l.0)));
    out.extend(like.maps.keys().map(|k| v.maps.get(k).copied()));
    for (k, slot) in like.slots.iter().enumerate() {
        out.push(Some(state.slots[k].pc));
        out.extend(slot.locals.keys().map(|n| v.slots[k].locals.get(n).map(|l| l.0)));
        out.extend(slot.arrays.keys().map(|n| v.slots[k].arrays.get(n).and_then(Row::whole)));
    }
    out
}

/// What z3 may spend on long runs, against however many claims of one proof.
pub fn far() -> Meter {
    Meter::new(super::super::solver::scale(BMC_TOTAL_WORK), Instant::now() + super::super::solver::hang_guard())
}

/// A run to a state in which `bad` holds, as [`reach`] finds it or a longer one that z3 does within what `most`
/// has left. So it is for what is told, and not for each fact that an attempt fails to keep.
/// A step that leaves the state as it was, such as an action whose guard is false, is no part of it.
pub fn reach_far(terms: &Terms, system: &System<'_>, names: &Names, bad: T, most: &Meter) -> Option<Run> {
    match search(terms, system, names, bad) {
        Searched::Found(run) => Some(run),
        Searched::Everything => None,
        Searched::Some => bmc(terms, system, names, bad, most),
    }
}

/// A shortest run found to a state in which `bad` holds. `bad` reads the state of `system`.
pub fn reach(terms: &Terms, system: &System<'_>, names: &Names, bad: T) -> Option<Run> {
    match search(terms, system, names, bad) {
        Searched::Found(run) => Some(run),
        Searched::Everything | Searched::Some => None,
    }
}

enum Searched {
    Found(Run),
    /// `bad` holds in no state that the steps reach, however many are taken.
    Everything,
    Some,
}

/// Nothing is found where the model of a step admits more than the program does.
fn search(terms: &Terms, system: &System<'_>, names: &Names, bad: T) -> Searched {
    if !system.world.weak.is_empty() || !system.world.mail.families.is_empty() || system.state.globals.values().any(|v| matches!(v, Val::Opaque(_))) {
        return Searched::Some;
    }
    let now = view(terms, &system.state);
    let every = || system.transitions.iter().chain(&system.mirrored);
    let states: Vec<_> = std::iter::once(&system.init).chain(every().map(|s| &s.next)).collect();
    let mut unknown = unknown(terms, &system.state, &states);
    unknown.extend(system.witnesses.global_count_vars(&system.state));
    if reads(terms, bad, &unknown) {
        return Searched::Some;
    }
    let follows = |s: &Transition| {
        let ends = s.sites.iter().filter(|s| s.kind.ends()).map(|s| s.when);
        !s.when.iter().copied().chain(ends).any(|t| reads(terms, t, &unknown))
    };
    let vars = leaves(&now, &now, &system.state);
    let known = |after: Vec<Option<T>>| -> Vec<Option<T>> {
        after.into_iter().zip(&vars).map(|(t, var)| t.filter(|_| var.is_none_or(|var| !unknown.contains(&var)))).collect()
    };
    let first = known(leaves(&now, &view(terms, &system.init), &system.init));
    let steps: Vec<(&Transition, Vec<Option<T>>)> =
        every().filter(|s| follows(s)).map(|s| (s, known(leaves(&now, &view(terms, &s.next), &s.next)))).collect();
    let mut seed = 0x9e37_79b9_7f4a_7c15u64;
    let mut roll = move || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    let mut scratch = Memo::new(terms.len());
    let one_instance = system.params.is_empty() && !system.state.slots.iter().any(|s| system.world.procs[s.set].symbolic);
    for round in 0..4u64 {
        let mut fixed = Env::default();
        for (n, (_, t, given)) in system.params.iter().enumerate() {
            let v = match (round, given) {
                (0, Some(v)) => *v,
                _ => (round + n as u64) % 4 + 1,
            };
            fixed.insert(*t, Value::Word(v));
        }
        let mut pick = |sort: Sort| match sort {
            Sort::Scalar(Scalar::Bool) => Value::Word(roll() & 1),
            Sort::Scalar(Scalar::Int) => Value::Int(i128::from(roll() % 4)),
            Sort::Scalar(_) => Value::Word(roll() % 4),
            Sort::Array(_) => Value::Words(Arc::default(), roll() % 2),
            Sort::Map(_) => Value::Table(Arc::default(), 0),
        };
        let mut counts: BTreeMap<usize, u64> = BTreeMap::new();
        let mut large = false;
        for slot in &system.state.slots {
            let shape = &system.world.procs[slot.set];
            if shape.symbolic {
                let (lo, hi) = (terms.word(shape.lo, &mut fixed, &mut pick), terms.word(shape.hi, &mut fixed, &mut pick));
                let k = counts.entry(slot.set).or_default();
                fixed.insert(slot.index, Value::Word(lo.wrapping_add(*k)));
                fixed.insert(slot.exists, Value::Word(u64::from(lo.wrapping_add(*k) < hi)));
                *k += 1;
            }
        }
        for v in system.state.globals.values().chain(system.state.slots.iter().flat_map(|s| s.locals.values())) {
            if let Val::Words { len, .. } = v {
                large |= terms.word(*len, &mut fixed, &mut pick) > EXACT;
            }
        }
        let mut memo = fixed.clone();
        memo.extend(system.state.slots.iter().map(|s| (s.pc, Value::Word(0))));
        large |= system.start_drawn || system.start_sites.iter().any(|s| s.kind.ends() && terms.word(s.when, &mut memo, &mut pick) == 1);
        if large {
            continue;
        }
        let mut drew = false;
        let mut started = |s: Sort| {
            drew = true;
            pick(s)
        };
        let start: Vec<Option<Value>> = first.iter().map(|t| t.map(|t| terms.value(t, &mut memo, &mut started))).collect();
        if drew && first.iter().flatten().any(|t| terms.constants(&[*t]).iter().any(|c| !fixed.contains_key(c) && !absent(terms, *c))) {
            continue;
        }
        let mut here = fixed.clone();
        here.extend(vars.iter().zip(&start).filter_map(|(var, v)| Some(((*var)?, v.clone()?))));
        if system.shape.iter().any(|t| terms.word(*t, &mut here, &mut pick) == 0) {
            continue;
        }
        // Whether no value was drawn and no state left out.
        let mut exact = one_instance && !drew;
        let mut seen: HashSet<Vec<Option<Value>>> = HashSet::from([start.clone()]);
        let mut nodes = vec![Node { state: start, from: None }];
        let mut queue = VecDeque::from([0]);
        while let Some(n) = queue.pop_front() {
            // What the state says comes before the mark, and every step is tried from there.
            scratch.clear();
            let said = vars.iter().zip(&nodes[n].state).filter_map(|(var, v)| Some(((*var)?, v.clone()?)));
            let env: Env = fixed.iter().map(|(t, v)| (*t, v.clone())).chain(said).collect();
            env.iter().for_each(|(t, v)| scratch.put(*t, v.clone()));
            let mark = scratch.mark();
            let mut unsure = false;
            let mut guess = |s: Sort| {
                unsure = true;
                pick(s)
            };
            if terms.word(bad, &mut scratch, &mut guess) == 1 && !unsure {
                return Searched::Found(retrace(terms, system, names, &nodes, n, &steps, &env));
            }
            exact &= !unsure;
            for (k, (step, after)) in steps.iter().enumerate() {
                for _ in 0..DRAWS {
                    scratch.back(mark);
                    let mut drew = false;
                    let mut choose = |s: Sort| {
                        drew = true;
                        pick(s)
                    };
                    let runs = step.when.iter().all(|t| terms.word(*t, &mut scratch, &mut choose) == 1)
                        && !step.drawn && !step.sites.iter().any(|s| s.kind.ends() && terms.word(s.when, &mut scratch, &mut choose) == 1);
                    exact &= !(runs && nodes.len() >= STATES);
                    if runs && nodes.len() < STATES {
                        let state: Vec<Option<Value>> = after.iter().map(|t| t.map(|t| terms.value(t, &mut scratch, &mut choose))).collect();
                        if seen.insert(state.clone()) {
                            queue.push_back(nodes.len());
                            nodes.push(Node { state, from: Some((n, k)) });
                        }
                    }
                    exact &= !drew;
                    if !drew {
                        break;
                    }
                }
            }
        }
        if exact {
            return Searched::Everything;
        }
    }
    Searched::Some
}

fn send_new(z3: &mut Solver, terms: &Terms, declared: &mut Set, asserts: &[T]) -> Result<(), Halt> {
    let mut text = String::new();
    for &t in asserts {
        terms.declare(t, declared, &mut text);
    }
    for &t in asserts {
        text.push_str(&format!("(assert {})\n", terms.text(t)));
    }
    if text.is_empty() { Ok(()) } else { z3.send(&text) }
}

fn bmc(orig_terms: &Terms, system: &System<'_>, names: &Names, bad: T, meter: &Meter) -> Option<Run> {
    if meter.left() == 0 || system.start_drawn || !system.world.weak.is_empty() || !system.world.mail.families.is_empty() {
        return None;
    }
    let mut terms = orig_terms.clone();
    let now = view(&terms, &system.state);
    let every = || system.transitions.iter().chain(&system.mirrored);
    let states: Vec<_> = std::iter::once(&system.init).chain(every().map(|s| &s.next)).collect();
    let mut unknown = unknown(&terms, &system.state, &states);
    unknown.extend(system.witnesses.global_count_vars(&system.state));
    if reads(&terms, bad, &unknown) {
        return None;
    }
    let follows = |s: &Transition| {
        let ends = s.sites.iter().filter(|s| s.kind.ends()).map(|s| s.when);
        !s.drawn && !s.when.iter().copied().chain(ends).any(|t| reads(&terms, t, &unknown))
    };
    let all_vars = leaves(&now, &now, &system.state);
    let all_first = leaves(&now, &view(&terms, &system.init), &system.init);
    let mut active_indices = Vec::new();
    let mut vars = Vec::new();
    let mut init_state = Vec::new();
    let mut seen_vars = Set::default();
    for (idx, (v, init)) in all_vars.iter().zip(&all_first).enumerate() {
        if let (Some(var_t), Some(init_t)) = (*v, *init) {
            if !unknown.contains(&var_t) && seen_vars.insert(var_t) {
                active_indices.push(idx);
                vars.push(var_t);
                init_state.push(init_t);
            }
        }
    }
    let steps: Vec<(&Transition, Vec<Option<T>>)> = every()
        .filter(|s| follows(s))
        .map(|s| {
            let after_all = leaves(&now, &view(&terms, &s.next), &s.next);
            let after = active_indices.iter().map(|&idx| after_all[idx]).collect();
            (s, after)
        })
        .collect();
    if steps.is_empty() || steps.len() > BMC_MAX_STEPS {
        return None;
    }
    let whole: Vec<bool> = steps
        .iter()
        .map(|(s, after)| {
            let all = leaves(&now, &view(&terms, &s.next), &s.next);
            after.iter().all(Option::is_some) && (0..all.len()).all(|k| active_indices.contains(&k) || all[k] == all_vars[k])
        })
        .collect();
    let mut fixed_consts: Set = system.params.iter().map(|(_, t, _)| *t).collect();
    for slot in &system.state.slots {
        fixed_consts.insert(slot.index);
        fixed_consts.insert(slot.exists);
    }
    let mut init_roots: Vec<T> = init_state.clone();
    init_roots.extend(&system.starts);
    if terms.constants(&init_roots).into_iter().any(|c| !fixed_consts.contains(&c) && !absent(&terms, c)) {
        return None;
    }
    let state_var_set: Set = vars.iter().copied().collect();
    let step_choices: Vec<Vec<T>> = steps
        .iter()
        .map(|(step, after)| {
            let mut roots: Vec<T> = step.when.clone();
            roots.extend(step.sites.iter().filter(|s| s.kind.ends()).map(|s| s.when));
            roots.extend(after.iter().flatten().copied());
            terms
                .constants(&roots)
                .into_iter()
                .filter(|c| !state_var_set.contains(c) && !fixed_consts.contains(c) && !absent(&terms, *c))
                .collect()
        })
        .collect();
    let changes: Vec<bool> = (0..vars.len())
        .map(|i| steps.iter().any(|(_, after)| after[i].is_some_and(|t| t != vars[i])))
        .collect();
    let guard = Instant::now() + super::super::solver::hang_guard();
    let mut z3 = Solver::start(guard).ok()?;
    z3.off = true;
    let mut declared = Set::default();
    let init_into_base: HashMap<T, T> = vars.iter().copied().zip(init_state.iter().copied()).collect();
    let mut base_asserts = Vec::new();
    for &t in system.shape.iter().chain(&system.starts) {
        let mut into = init_into_base.clone();
        base_asserts.push(terms.moved(t, &mut into));
    }
    for site in system.start_sites.iter().filter(|s| s.kind.ends()) {
        let mut into = init_into_base.clone();
        let bad_start = terms.moved(site.when, &mut into);
        base_asserts.push(terms.not(bad_start));
    }
    send_new(&mut z3, &terms, &mut declared, &base_asserts).ok()?;

    let mut cur_state = init_state;
    let mut acts: Vec<T> = Vec::new();
    let mut idle: Vec<T> = Vec::new();
    for depth in 0..=BMC_MAX_DEPTH {
        if depth > 0 {
            let next_state: Vec<T> = (0..vars.len())
                .map(|i| {
                    if changes[i] {
                        terms.fresh(&format!("__bmc_s{depth}_{i}"), terms.sort(vars[i]))
                    } else {
                        cur_state[i]
                    }
                })
                .collect();
            let act_d = terms.fresh(&format!("__bmc_act_{depth}"), Sort::Scalar(Scalar::Bv(32)));
            let step_count = terms.bv(32, (steps.len() + 1) as u64);
            let mut step_asserts = vec![terms.cmp("bvult", act_d, step_count)];
            let base_into: HashMap<T, T> = vars.iter().copied().zip(cur_state.iter().copied()).collect();
            for (m, (step, after)) in steps.iter().enumerate() {
                let mut into = base_into.clone();
                for &c in &step_choices[m] {
                    let fresh_c = terms.fresh(&format!("__bmc_c{depth}_{m}_{c}"), terms.sort(c));
                    into.insert(c, fresh_c);
                }
                let mut conds: Vec<T> = step.when.iter().map(|&w| terms.moved(w, &mut into)).collect();
                for site in step.sites.iter().filter(|s| s.kind.ends()) {
                    let bad_site = terms.moved(site.when, &mut into);
                    conds.push(terms.not(bad_site));
                }
                for (i, next_t) in next_state.iter().enumerate() {
                    if !changes[i] {
                        continue;
                    }
                    if let Some(after_t) = after[i] {
                        let moved = terms.moved(after_t, &mut into);
                        conds.push(terms.eq(*next_t, moved));
                    }
                }
                let body = terms.and(&conds);
                let act_is = terms.bv(32, m as u64);
                let chosen = terms.eq(act_d, act_is);
                step_asserts.push(terms.implies(chosen, body));
            }
            let stutter_conds: Vec<T> = (0..vars.len())
                .filter(|&i| changes[i])
                .map(|i| terms.eq(next_state[i], cur_state[i]))
                .collect();
            let stutter_body = terms.and(&stutter_conds);
            let stutter_id = terms.bv(32, steps.len() as u64);
            let stutter_act = terms.eq(act_d, stutter_id);
            step_asserts.push(terms.implies(stutter_act, stutter_body));
            send_new(&mut z3, &terms, &mut declared, &step_asserts).ok()?;
            acts.push(act_d);
            idle.push(stutter_body);
            cur_state = next_state;
        }
        if !BMC_MILESTONES.contains(&depth) {
            continue;
        }
        if meter.left() == 0 {
            return None;
        }
        let mut bad_into: HashMap<T, T> = vars.iter().copied().zip(cur_state.iter().copied()).collect();
        let bad_d = terms.moved(bad, &mut bad_into);
        if terms.as_bool(bad_d) == Some(false) {
            continue;
        }
        z3.send("(push)\n").ok()?;
        let mut scope_declared = declared.clone();
        if send_new(&mut z3, &terms, &mut scope_declared, &[bad_d]).is_err() {
            return None;
        }
        let step_meter = meter.apart(BMC_STEP_WORK.min(meter.left()));
        let verdict = z3.check_run(&step_meter);
        if meter.charge(step_meter.spent()).is_err() {
            return None;
        }
        match verdict {
            Ok(Verdict::Sat) => {
                let mut query_terms: Vec<T> = acts.clone();
                let params_start = query_terms.len();
                query_terms.extend(system.params.iter().map(|(_, t, _)| *t));
                let idx_start = query_terms.len();
                query_terms.extend(system.state.slots.iter().map(|s| s.index));
                let exists_start = query_terms.len();
                query_terms.extend(system.state.slots.iter().map(|s| s.exists));
                let scalars_start = query_terms.len();
                let scalar_pairs: Vec<(T, T)> = vars
                    .iter()
                    .copied()
                    .zip(cur_state.iter().copied())
                    .filter(|(v, _)| terms.is_word(*v) || terms.sort(*v) == Sort::Scalar(Scalar::Bool))
                    .collect();
                query_terms.extend(scalar_pairs.iter().map(|(_, t)| *t));
                let idle_start = query_terms.len();
                query_terms.extend(&idle);
                let mut parsed = vec![0u64; query_terms.len()];
                let mut z3_pos = Vec::new();
                let mut names_q = Vec::new();
                for (pos, &t) in query_terms.iter().enumerate() {
                    if let Some(v) = terms.as_bv(t) {
                        parsed[pos] = v;
                    } else if let Some(b) = terms.as_bool(t) {
                        parsed[pos] = u64::from(b);
                    } else if terms.constants(&[t]).iter().all(|c| scope_declared.contains(c)) {
                        z3_pos.push(pos);
                        names_q.push(terms.text(t));
                    }
                }
                if !names_q.is_empty() {
                    let raw = z3.values(&names_q).ok()?;
                    for (pos, v) in z3_pos.into_iter().zip(&raw) {
                        parsed[pos] = number(v).unwrap_or(0);
                    }
                }
                let act_vals = &parsed[..params_start];
                let param_vals = &parsed[params_start..idx_start];
                let slot_indices = &parsed[idx_start..exists_start];
                let slot_exists = &parsed[exists_start..scalars_start];
                let scalar_vals = &parsed[scalars_start..idle_start];
                let idle_vals = &parsed[idle_start..];
                let mut state_vals: HashMap<T, u64> = HashMap::new();
                for ((n, t, _), &v) in system.params.iter().zip(param_vals) {
                    let _ = n;
                    state_vals.insert(*t, v);
                }
                for (slot, (&idx, &ex)) in system.state.slots.iter().zip(slot_indices.iter().zip(slot_exists)) {
                    state_vals.insert(slot.index, idx);
                    state_vals.insert(slot.exists, ex);
                }
                for ((var_t, _), &val) in scalar_pairs.iter().zip(scalar_vals) {
                    state_vals.insert(*var_t, val);
                }
                let mut taken = Vec::new();
                let mut movers = Vec::new();
                for (&m, &idle) in act_vals.iter().zip(idle_vals) {
                    if m as usize >= steps.len() || (idle == 1 && whole[m as usize]) {
                        continue;
                    }
                    let Some((step, _)) = steps.get(m as usize) else { continue };
                    let slot = &system.state.slots[step.slot];
                    let shape = &system.world.procs[slot.set];
                    let index = terms.as_bv(slot.index).unwrap_or(slot_indices[step.slot]);
                    let who = if shape.domain.is_some() { format!("{}[{index}]", shape.name) } else { shape.name.clone() };
                    let l = &system.locations[slot.set][step.from];
                    taken.push(format!("{who} at line {} (`{}`)", l.line, l.text));
                    movers.push(who);
                }
                let ends = stuck::state(&terms, system, names, &mut |t| state_vals.get(&t).copied());
                let values = system.params.iter().zip(param_vals).map(|((n, _, _), &v)| (n.clone(), v)).collect();
                return Some(Run { values, steps: taken, movers, ends });
            }
            Ok(Verdict::Unsat) => z3.send("(pop)\n").ok()?,
            // A question about longer runs asks about these too, so it is harder still.
            Ok(Verdict::Unknown) | Err(_) => return None,
        }
    }
    None
}

/// Whether the constant only fills an option that holds nothing.
fn absent(terms: &Terms, t: T) -> bool {
    terms.name_of(t).is_some_and(|n| n == "absent" || n.contains(".unwrap"))
}

fn retrace(terms: &Terms, system: &System<'_>, names: &Names, nodes: &[Node], end: usize, steps: &[(&Transition, Vec<Option<T>>)], env: &Env) -> Run {
    let (mut taken, mut movers) = (Vec::new(), Vec::new());
    let mut at = end;
    while let Some((before, k)) = nodes[at].from {
        let step = steps[k].0;
        let slot = &system.state.slots[step.slot];
        let shape = &system.world.procs[slot.set];
        let index = terms.as_bv(slot.index).or_else(|| env.get(&slot.index).map(Value::word)).unwrap_or(0);
        let who = if shape.domain.is_some() { format!("{}[{index}]", shape.name) } else { shape.name.clone() };
        let l = &system.locations[slot.set][step.from];
        taken.push(format!("{who} at line {} (`{}`)", l.line, l.text));
        movers.push(who);
        at = before;
    }
    taken.reverse();
    movers.reverse();
    let mut known = env.clone();
    let mut none = |_: Sort| Value::Word(0);
    let ends = stuck::state(terms, system, names, &mut |t| {
        let lacks = terms.is_constant(t) && !env.contains_key(&t);
        (!lacks).then(|| terms.word(t, &mut known, &mut none))
    });
    let values = system.params.iter().map(|(n, t, _)| (n.clone(), env.get(t).map_or(0, Value::word))).collect();
    Run { values, steps: taken, movers, ends }
}
