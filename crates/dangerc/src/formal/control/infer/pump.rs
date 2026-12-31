//! Shows that an overflow is reachable when only a run of billions of steps gets there.
//!
//! One process repeats a loop while the others stay where they start, or several take turns. Each round
//! adds the same amounts to the same words, arrays, and tracked maps (such as waiting mailboxes), so
//! round `k` starts from a state that is linear in `k`. The solver confirms that every round leads to
//! the next one unless it overflows, and that some round does.

use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};
use std::sync::Arc;

use super::super::eval::{Kind, State};
use super::super::facts::{view, Row};
use super::super::mail::Seen;
use super::super::solver::{Halt, Verdict};
use super::super::steps::System;
use super::super::term::{Env, Scalar, Set, Sort, Value, BOOL, T};
use super::{Gap, Search};

const STEPS: usize = 700;
/// The steps of a run in which processes take turns.
const TOGETHER: usize = 900;
/// The steps of a round-robin run across processes.
const ROUND_ROBIN_STEPS: usize = 480;
/// Constants to try for the values a step draws.
const DRAWS: u64 = 3;

/// How many rounds are put to the solver.
const TRIES: usize = 24;
const ROUND_ROBIN_TRIES: usize = 16;

/// Most non-default entries in a linearly tracked map (such as a mailbox).
const MAX_TABLE_ENTRIES: usize = 8;
/// Most copies pushed to an ordered queue by one step.
const MAX_QUEUE_PUSH: u64 = 16;

type Queues = BTreeMap<(usize, u64), VecDeque<(usize, Vec<u64>)>>;

/// Which processes move and how nondeterminism is ordered.
#[derive(Clone, Copy, PartialEq)]
enum Movers {
    One(usize),
    OneAlt(usize),
    /// Each goes on until it cannot, or until it only comes back to what was before. Then the next one does.
    Turns { alt: bool },
    /// Processes advance in rotating order one step at a time.
    RoundRobin { alt: bool },
}

impl Movers {
    fn alt(self) -> bool {
        match self {
            Movers::One(_) => false,
            Movers::OneAlt(_) => true,
            Movers::Turns { alt } | Movers::RoundRobin { alt } => alt,
        }
    }

    fn one(self) -> Option<usize> {
        match self {
            Movers::One(s) | Movers::OneAlt(s) => Some(s),
            Movers::Turns { .. } | Movers::RoundRobin { .. } => None,
        }
    }

    fn is_turns(self) -> bool {
        matches!(self, Movers::Turns { .. })
    }

    fn is_round_robin(self) -> bool {
        matches!(self, Movers::RoundRobin { .. })
    }
}

#[derive(Clone)]
struct MapInfo {
    key_sorts: Vec<Scalar>,
    key_masks: Vec<u64>,
    val_sort: Scalar,
    val_mask: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Delta {
    Scalar(Value),
    Table(Vec<(Vec<u64>, u64)>),
}

/// A round that was put to the solver in vain: where in the run it began, how many steps it had, and what it added.
struct Failed {
    start: usize,
    length: usize,
    delta: Vec<Delta>,
    drew_deltas: Vec<Vec<u64>>,
}

fn scalar_mask(s: Scalar) -> u64 {
    match s {
        Scalar::Bv(w) if w < 64 => (1 << w) - 1,
        Scalar::Bool => 1,
        _ => u64::MAX,
    }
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

/// One step of the run: which transition, from which values, what it drew, and ordered FIFO queues.
struct Taken {
    step: usize,
    from: Vec<Value>,
    drew: Vec<(T, u64)>,
    queues: Queues,
}

impl Taken {
    /// Whether it is the same step with the same drawn constant variables, from whatever values.
    fn repeats(&self, other: &Taken) -> bool {
        self.step == other.step
            && self.drew.len() == other.drew.len()
            && self.drew.iter().zip(&other.drew).all(|((ta, _), (tb, _))| ta == tb)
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

fn delta_of(a: &Value, b: &Value, mask: u64, map: Option<&MapInfo>) -> Option<Delta> {
    if let (Value::Table(ra, defa), Value::Table(rb, defb)) = (a, b) {
        let info = map?;
        if defa != defb || ra.len() != rb.len() || ra.len() > MAX_TABLE_ENTRIES {
            return None;
        }
        let mut entries = Vec::with_capacity(ra.len());
        for ((ka, va), (kb, vb)) in ra.iter().zip(rb.iter()) {
            if ka.len() != info.key_sorts.len() || kb.len() != info.key_sorts.len() {
                return None;
            }
            let mut kd = Vec::with_capacity(ka.len());
            for ((&ak, &bk), (&ks, &km)) in ka.iter().zip(kb.iter()).zip(info.key_sorts.iter().zip(&info.key_masks)) {
                let d = bk.wrapping_sub(ak) & km;
                if ks == Scalar::Bool && d != 0 {
                    return None;
                }
                kd.push(d);
            }
            let dv = vb.wrapping_sub(*va) & info.val_mask;
            if info.val_sort == Scalar::Bool && dv != 0 {
                return None;
            }
            entries.push((kd, dv));
        }
        return Some(Delta::Table(entries));
    }
    grown(a, b, mask).map(Delta::Scalar)
}

fn delta_still(d: &Delta) -> bool {
    match d {
        Delta::Scalar(v) => still(v),
        Delta::Table(entries) => entries.iter().all(|(kd, dv)| kd.iter().all(|&x| x == 0) && *dv == 0),
    }
}

fn delta_scaled(d: &Delta, times: u64, mask: u64, map: Option<&MapInfo>) -> Delta {
    match d {
        Delta::Scalar(v) => Delta::Scalar(scaled(v, times, mask)),
        Delta::Table(entries) => {
            let info = map.expect("map info for Table delta");
            let scaled_entries = entries
                .iter()
                .map(|(kd, dv)| {
                    let sk = kd
                        .iter()
                        .zip(&info.key_masks)
                        .map(|(&x, &km)| x.wrapping_mul(times) & km)
                        .collect();
                    (sk, dv.wrapping_mul(times) & info.val_mask)
                })
                .collect();
            Delta::Table(scaled_entries)
        }
    }
}

fn apply_delta(v: &Value, d: &Delta, k: u64, mask: u64, map: Option<&MapInfo>) -> Option<Value> {
    match (v, d) {
        (Value::Table(rows, rest), Delta::Table(entries)) => {
            let info = map?;
            if rows.len() != entries.len() {
                return None;
            }
            let mut seen_keys = BTreeSet::new();
            let mut out = BTreeMap::new();
            for ((base_key, base_val), (kd, dv)) in rows.iter().zip(entries.iter()) {
                let new_key: Vec<u64> = base_key
                    .iter()
                    .zip(kd.iter().zip(&info.key_masks))
                    .map(|(&bk, (&dk, &km))| bk.wrapping_add(dk.wrapping_mul(k)) & km)
                    .collect();
                if !seen_keys.insert(new_key.clone()) {
                    return None;
                }
                let new_val = base_val.wrapping_add(dv.wrapping_mul(k)) & info.val_mask;
                if new_val != *rest {
                    out.insert(new_key, new_val);
                }
            }
            Some(Value::Table(Arc::new(out), *rest))
        }
        (v, Delta::Scalar(by)) => Some(changed(v, by, mask, |base, by| base.wrapping_add(by.wrapping_mul(k)))),
        _ => None,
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

fn queues_steady(
    q0: &Queues,
    q1: &Queues,
    q2: &Queues,
    ordered_waiting: &[(usize, usize)],
    map_infos: &[Option<MapInfo>],
) -> bool {
    if ordered_waiting.is_empty() {
        return true;
    }
    if q0.len() != q1.len() || q1.len() != q2.len() {
        return false;
    }
    let masks_for = |fam: usize| -> Option<&[u64]> {
        ordered_waiting
            .iter()
            .find(|(_, f)| *f == fam)
            .and_then(|(vi, _)| map_infos[*vi].as_ref())
            .map(|info| info.key_masks.as_slice())
    };
    for ((r0, d0), ((r1, d1), (r2, d2))) in q0.iter().zip(q1.iter().zip(q2.iter())) {
        if r0 != r1 || r1 != r2 || d0.len() != d1.len() || d1.len() != d2.len() {
            return false;
        }
        for ((f0, k0), ((f1, k1), (f2, k2))) in d0.iter().zip(d1.iter().zip(d2.iter())) {
            if f0 != f1 || f1 != f2 || k0.len() != k1.len() || k1.len() != k2.len() {
                return false;
            }
            let Some(masks) = masks_for(*f0) else { return false };
            for j in 0..k0.len() {
                let m = masks.get(j).copied().unwrap_or(u64::MAX);
                if k1[j].wrapping_sub(k0[j]) & m != k2[j].wrapping_sub(k1[j]) & m {
                    return false;
                }
            }
        }
    }
    true
}

fn update_queues(
    old_q: &Queues,
    now: &[Value],
    after: &[Value],
    ordered_waiting: &[(usize, usize)],
    system: &System<'_>,
    took_signed: bool,
) -> Option<Queues> {
    if ordered_waiting.is_empty() {
        return Some(Queues::new());
    }
    let mut q = old_q.clone();
    let mut pushes: Vec<(usize, Vec<u64>, u64)> = Vec::new();
    let mut pops: Vec<(usize, Vec<u64>, u64)> = Vec::new();
    for &(var_idx, fam) in ordered_waiting {
        let (Value::Table(before, bdef), Value::Table(curr, cdef)) = (&now[var_idx], &after[var_idx]) else {
            return None;
        };
        let keys: BTreeSet<&Vec<u64>> = before.keys().chain(curr.keys()).collect();
        for key in keys {
            let a = before.get(key).copied().unwrap_or(*bdef);
            let b = curr.get(key).copied().unwrap_or(*cdef);
            if b > a {
                let d = b - a;
                if d > MAX_QUEUE_PUSH {
                    return None;
                }
                pushes.push((fam, key.clone(), d));
            } else if a > b {
                pops.push((fam, key.clone(), a - b));
            }
        }
    }
    if took_signed && pops.is_empty() {
        return None;
    }
    for (fam, key, d) in pops {
        if d != 1 || key.is_empty() {
            return None;
        }
        let to_set = system.world.mail.families[fam].to;
        let queue = q.get_mut(&(to_set, key[0]))?;
        if queue.front().is_none_or(|(f, k)| *f != fam || *k != key) {
            return None;
        }
        queue.pop_front();
        if queue.is_empty() {
            q.remove(&(to_set, key[0]));
        }
    }
    for (fam, key, d) in pushes {
        if key.is_empty() {
            return None;
        }
        let to_set = system.world.mail.families[fam].to;
        let queue = q.entry((to_set, key[0])).or_default();
        for _ in 0..d {
            queue.push_back((fam, key.clone()));
        }
    }
    Some(q)
}

impl Search<'_, '_> {
    /// The words and arrays of a state (maps are appended via cone-of-influence in `pump`).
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
        if system.start_drawn
            || system.start_sites.iter().any(|s| s.kind.ends())
            || !system.transitions.iter().any(|t| !t.drawn && t.sites.iter().any(|s| s.kind == Kind::Overflow))
        {
            return Ok(None);
        }
        let mut firsts: BTreeMap<usize, usize> = BTreeMap::new();
        for t in &system.transitions {
            firsts.entry(system.state.slots[t.slot].set).or_insert(t.slot);
        }
        let firsts: Vec<usize> = firsts.into_values().collect();
        let several = system.transitions.iter().map(|t| t.slot).collect::<BTreeSet<_>>().len() > 1;
        let state_vars: Set = self.followed(&system.state).into_iter().flatten().collect();
        let param_vars: Set = system.params.iter().map(|(_, t, _)| *t).collect();
        let slot_vars: Set = system.state.slots.iter().flat_map(|s| [s.index, s.exists]).collect();
        let map_vars: Set = view(&self.terms, &system.state).maps.into_values().collect();
        let mut seen_places: BTreeSet<(usize, usize)> = BTreeSet::new();
        let mut has_branching = false;
        for t in &system.transitions {
            if !seen_places.insert((t.slot, t.from)) || t.arrival.is_some() {
                has_branching = true;
                break;
            }
            let consts = self.terms.constants(&t.when);
            if consts.iter().any(|c| {
                !state_vars.contains(c)
                    && !param_vars.contains(c)
                    && !slot_vars.contains(c)
                    && !map_vars.contains(c)
            }) {
                has_branching = true;
                break;
            }
        }
        let mut schedules: Vec<Movers> = firsts.iter().copied().map(Movers::One).collect();
        if several {
            schedules.push(Movers::Turns { alt: false });
            schedules.push(Movers::RoundRobin { alt: false });
        }
        if has_branching {
            schedules.extend(firsts.iter().copied().map(Movers::OneAlt));
            if several {
                schedules.push(Movers::Turns { alt: true });
                schedules.push(Movers::RoundRobin { alt: true });
            }
        }
        for movers in schedules {
            if let Some(gap) = self.pump(movers)? {
                return Ok(Some(gap));
            }
        }
        Ok(None)
    }

    fn pump(&mut self, movers: Movers) -> Result<Option<Gap>, Halt> {
        let system = self.system;
        let (Some(mut vars), Some(mut first)) = (self.followed(&system.state), self.followed(&system.init)) else {
            return Ok(None);
        };
        let now_maps = view(&self.terms, &system.state).maps;
        let init_maps = view(&self.terms, &system.init).maps;
        let map_by_var: BTreeMap<T, String> = now_maps.iter().map(|(n, &t)| (t, n.clone())).collect();
        let has_weak = !system.world.weak.is_empty();
        let one_slot = movers.one();

        let mut base_nexts: BTreeMap<usize, Vec<T>> = BTreeMap::new();
        let mut t_maps: BTreeMap<usize, BTreeMap<String, T>> = BTreeMap::new();
        let mut read_map_names: BTreeSet<String> = BTreeSet::new();
        for (k, t) in system.transitions.iter().enumerate().filter(|(_, t)| one_slot.is_none_or(|s| s == t.slot)) {
            if t.drawn {
                continue;
            }
            let Some(next) = self.followed(&t.next) else { return Ok(None) };
            if next.len() != vars.len() {
                return Ok(None);
            }
            let mut roots = t.when.clone();
            roots.extend(t.sites.iter().map(|s| s.when));
            roots.extend(&next);
            let consts = self.terms.constants(&roots);
            if has_weak && consts.iter().any(|&c| self.is_weak_const(c)) {
                continue;
            }
            for &c in &consts {
                if let Some(name) = map_by_var.get(&c) {
                    read_map_names.insert(name.clone());
                }
            }
            if let Some(arrival) = &t.arrival {
                for choice in &arrival.choices {
                    let wait_var = system.world.mail.map(&system.state, Seen::Waiting, choice.family);
                    if let Some(name) = map_by_var.get(&wait_var) {
                        read_map_names.insert(name.clone());
                    }
                }
            }
            t_maps.insert(k, view(&self.terms, &t.next).maps);
            base_nexts.insert(k, next);
        }
        if base_nexts.is_empty() {
            return Ok(None);
        }

        let mut prev_len = 0usize;
        while read_map_names.len() > prev_len {
            prev_len = read_map_names.len();
            let snapshot: Vec<String> = read_map_names.iter().cloned().collect();
            let mut drop_keys = Vec::new();
            for (&k, maps) in &t_maps {
                for name in &snapshot {
                    let Some(&mt) = maps.get(name) else {
                        drop_keys.push(k);
                        break;
                    };
                    if mt == now_maps[name] {
                        continue;
                    }
                    let consts = self.terms.constants(&[mt]);
                    if has_weak && consts.iter().any(|&c| self.is_weak_const(c)) {
                        drop_keys.push(k);
                        break;
                    }
                    for &c in &consts {
                        if let Some(other) = map_by_var.get(&c) {
                            read_map_names.insert(other.clone());
                        }
                    }
                }
            }
            for k in drop_keys {
                t_maps.remove(&k);
                base_nexts.remove(&k);
            }
        }
        if base_nexts.is_empty() {
            return Ok(None);
        }

        let mut all_roots: Vec<T> = Vec::new();
        for (&k, next) in &base_nexts {
            let t = &system.transitions[k];
            all_roots.extend(&t.when);
            all_roots.extend(t.sites.iter().map(|s| s.when));
            all_roots.extend(next);
            for name in &read_map_names {
                if let Some(&mt) = t_maps[&k].get(name) {
                    all_roots.push(mt);
                }
            }
        }

        let mut map_infos: Vec<Option<MapInfo>> = vec![None; vars.len()];
        let mut ordered_waiting: Vec<(usize, usize)> = Vec::new();
        for name in &read_map_names {
            let map_var = now_maps[name];
            let Some(&init_var) = init_maps.get(name) else { return Ok(None) };
            if t_maps.values().any(|m| !m.contains_key(name)) {
                return Ok(None);
            }
            let Sort::Map(val_sort) = self.terms.sort(map_var) else { return Ok(None) };
            let waiting_family = (0..system.world.mail.families.len())
                .find(|&fam| system.world.mail.map(&system.state, Seen::Waiting, fam) == map_var);
            let key_sorts = if let Some(fam) = waiting_family {
                super::super::mail::sorts(&system.world, &system.world.mail.families[fam])
            } else {
                let Some(sorts) = self.terms.map_key_sorts(&all_roots, map_var) else {
                    return Ok(None);
                };
                sorts
            };
            let key_masks = key_sorts.iter().copied().map(scalar_mask).collect();
            let var_idx = vars.len();
            if let Some(fam) = waiting_family {
                if system.world.mail.families[fam].signed {
                    ordered_waiting.push((var_idx, fam));
                }
            }
            vars.push(map_var);
            first.push(init_var);
            for (&k, next) in &mut base_nexts {
                next.push(t_maps[&k][name]);
            }
            map_infos.push(Some(MapInfo {
                key_sorts,
                key_masks,
                val_sort,
                val_mask: scalar_mask(val_sort),
            }));
        }
        let nexts = base_nexts;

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
        let mut queues = Queues::new();
        let mut run: Vec<Taken> = Vec::new();
        let slots = system.state.slots.len();
        let alt = movers.alt();
        let (mut most, mut mover, mut tries) = match movers {
            Movers::One(slot) | Movers::OneAlt(slot) => (STEPS, slot, TRIES),
            Movers::Turns { .. } => (TOGETHER, 0, TRIES),
            Movers::RoundRobin { .. } => (ROUND_ROBIN_STEPS, 0, ROUND_ROBIN_TRIES),
        };
        let draw_order: [u64; DRAWS as usize] = if alt { [1, 2, 0] } else { [0, 1, 2] };
        let mut ordered_keys: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
        for &k in nexts.keys() {
            ordered_keys.entry(system.transitions[k].slot).or_default().push(k);
        }
        if alt {
            for keys in ordered_keys.values_mut() {
                keys.sort_by_key(|&k| {
                    let has_ov = system.transitions[k].sites.iter().any(|s| s.kind == Kind::Overflow);
                    (!has_ov, std::cmp::Reverse(k))
                });
            }
        }
        let mut first_at: HashMap<u64, usize> = HashMap::new();
        let mut failed: Vec<Failed> = Vec::new();
        let mut repeated = vec![0usize; most + 1];
        let step_once = |terms: &super::super::term::Terms, env: &Env, now: &[Value], queues: &Queues, run: &[Taken], k: usize, slot: usize| -> Option<(Taken, Vec<Value>, Queues)> {
            let t = &system.transitions[k];
            let next = &nexts[&k];
            let arrival_list = if t.arrival.is_some() {
                let mut list = super::messages::arrivals(t, system, env, terms);
                if alt {
                    list.reverse();
                }
                list
            } else {
                vec![Vec::new()]
            };
            let mut fallback: Option<(Taken, Vec<Value>, Queues)> = None;
            for binding in arrival_list {
                let took_signed = t.arrival.as_ref().is_some_and(|arr| {
                    binding.iter().any(|&(var, val)| var == arr.took && val == 1)
                        && arr.choices.iter().any(|c| system.world.mail.families[c.family].signed)
                });
                for &draw in &draw_order {
                    let mut here = env.clone();
                    for &(var, val) in &binding {
                        here.insert(var, Value::Word(val));
                    }
                    let mut drew_any = false;
                    let mut pick = |sort: Sort| {
                        drew_any = true;
                        match sort {
                            Sort::Scalar(Scalar::Int) => Value::Int(i128::from(draw)),
                            Sort::Scalar(_) => Value::Word(draw),
                            _ => Value::zero(sort),
                        }
                    };
                    let runs = t.when.iter().all(|w| terms.word(*w, &mut here, &mut pick) == 1)
                        && !t.sites.iter().any(|s| s.kind.ends() && terms.word(s.when, &mut here, &mut pick) == 1);
                    if runs {
                        let after: Vec<Value> = next.iter().map(|t| plain(terms.value(*t, &mut here, &mut pick))).collect();
                        let skip_same = (movers.is_turns() && (after == now || run.iter().any(|p| p.from == after)))
                            || (movers.is_round_robin() && after == now);
                        if skip_same {
                            if !drew_any {
                                break;
                            }
                            continue;
                        }
                        if let Some(next_q) = update_queues(queues, now, &after, &ordered_waiting, system, took_signed) {
                            let mut drew: Vec<(T, u64)> = here
                                .iter()
                                .filter(|(var, v)| {
                                    terms.is_constant(**var)
                                        && !env.contains_key(var)
                                        && matches!(v, Value::Word(_))
                                })
                                .map(|(var, v)| (*var, v.word()))
                                .collect();
                            drew.sort_unstable();
                            let candidate = (
                                Taken { step: k, from: now.to_vec(), drew, queues: queues.clone() },
                                after,
                                next_q,
                            );
                            let _ = slot;
                            if alt && candidate.1 == now {
                                if fallback.is_none() {
                                    fallback = Some(candidate);
                                }
                            } else {
                                return Some(candidate);
                            }
                        }
                    }
                    if !drew_any {
                        break;
                    }
                }
            }
            fallback
        };
        while run.len() < most {
            let mut env = fixed.clone();
            env.extend(vars.iter().zip(&now).map(|(t, v)| (*t, v.clone())));
            let mut found = None;
            let turns = if one_slot.is_some() { 1 } else { slots };
            'moves: for offset in 0..turns {
                let slot = if one_slot.is_some() { mover } else { (mover + offset) % slots };
                let Some(keys) = ordered_keys.get(&slot) else { continue };
                for &k in keys {
                    if let Some((taken, after, next_q)) = step_once(&self.terms, &env, &now, &queues, &run, k, slot) {
                        found = Some((taken, after, next_q, slot));
                        break 'moves;
                    }
                }
            }
            let Some((taken, after, next_q, slot)) = found else { return Ok(None) };
            mover = if movers.is_round_robin() { (slot + 1) % slots } else { slot };
            for back in 1..=run.len() {
                repeated[back] = if run[run.len() - back].repeats(&taken) { repeated[back] + 1 } else { 0 };
            }
            run.push(taken);
            now = after;
            queues = next_q;
            if one_slot.is_some() && most == STEPS && ordered_waiting.is_empty() {
                let hash = std::hash::BuildHasher::hash_one(first_at.hasher(), &run[run.len() - 1].from);
                let at = *first_at.entry(hash).or_insert(run.len() - 1);
                if at < run.len() - 1 && run[at].from == run[run.len() - 1].from {
                    most = most.min(run.len() + 2 * (run.len() - 1 - at));
                }
            }
            for start in (run.len().div_ceil(2)..run.len()).rev() {
                let length = run.len() - start;
                if tries > 0
                    && repeated[length] >= length
                    && self.steady(&run[start - length..], length, &now, &vars, &map_infos, &queues, &ordered_waiting)
                {
                    let Some(delta) = (0..vars.len())
                        .map(|v| delta_of(&run[start].from[v], &now[v], self.mask(vars[v]), map_infos[v].as_ref()))
                        .collect::<Option<Vec<Delta>>>()
                    else {
                        continue;
                    };
                    let Some(drew_deltas) = self.drew_deltas(&run[start..], &run[start - length..start]) else {
                        continue;
                    };
                    let seen = failed.iter().any(|it| {
                        if !length.is_multiple_of(it.length) {
                            return false;
                        }
                        let mult = (length / it.length) as u64;
                        repeated[it.length] >= length - it.length
                            && (0..it.length).all(|k| run[start + k].repeats(&run[it.start + k]))
                            && (0..vars.len()).all(|v| {
                                delta_scaled(&it.delta[v], mult, self.mask(vars[v]), map_infos[v].as_ref())
                                    == delta[v]
                            })
                            && drew_deltas.iter().enumerate().all(|(k, cur_d)| {
                                let ref_d = &it.drew_deltas[k % it.length];
                                cur_d.len() == ref_d.len()
                                    && cur_d
                                        .iter()
                                        .zip(ref_d.iter().zip(&run[start + k].drew))
                                        .all(|(&a, (&b, &(t, _)))| a == (b.wrapping_mul(mult) & self.mask(t)))
                            })
                    });
                    if seen {
                        continue;
                    }
                    tries -= 1;
                    if let Some(gap) = self.confirm(
                        start,
                        &run[start..],
                        &run[start - length..start],
                        &vars,
                        &map_infos,
                        &nexts,
                        &fixed,
                        &drew_deltas,
                    )? {
                        return Ok(Some(gap));
                    }
                    if tries == 0 {
                        return Ok(None);
                    }
                    failed.push(Failed { start, length, delta, drew_deltas });
                }
            }
        }
        Ok(None)
    }

    fn drew_deltas(&self, round: &[Taken], before: &[Taken]) -> Option<Vec<Vec<u64>>> {
        let mut out = Vec::with_capacity(round.len());
        for (cur, prev) in round.iter().zip(before) {
            if cur.drew.len() != prev.drew.len() {
                return None;
            }
            let mut step_d = Vec::with_capacity(cur.drew.len());
            for (&(tc, vc), &(tp, vp)) in cur.drew.iter().zip(&prev.drew) {
                if tc != tp {
                    return None;
                }
                let dv = vc.wrapping_sub(vp) & self.mask(tc);
                if self.terms.sort(tc) == BOOL && dv != 0 {
                    return None;
                }
                step_d.push(dv);
            }
            out.push(step_d);
        }
        Some(out)
    }

    /// Whether the last two rounds changed every word, array, tracked map, drawn value, and FIFO queue linearly.
    #[allow(clippy::too_many_arguments)]
    fn steady(
        &self,
        rounds: &[Taken],
        length: usize,
        now: &[Value],
        vars: &[T],
        map_infos: &[Option<MapInfo>],
        queues_now: &Queues,
        ordered_waiting: &[(usize, usize)],
    ) -> bool {
        let at = |k: usize| rounds.get(k).map_or(now, |t| t.from.as_slice());
        let gap = |v: usize, a: usize| delta_of(&at(a)[v], &at(a + length)[v], self.mask(vars[v]), map_infos[v].as_ref());
        let mut grows = false;
        let state_ok = (0..vars.len()).all(|v| {
            let (Some(a), Some(b)) = (gap(v, 0), gap(v, length)) else { return false };
            grows |= !delta_still(&a);
            a == b
        });
        if !state_ok || !grows {
            return false;
        }
        for k in 0..length {
            let (prev, cur) = (&rounds[k], &rounds[k + length]);
            if prev.drew.len() != cur.drew.len() {
                return false;
            }
            for (&(tp, vp), &(tc, vc)) in prev.drew.iter().zip(&cur.drew) {
                if tp != tc {
                    return false;
                }
                if self.terms.sort(tp) == BOOL && vp != vc {
                    return false;
                }
            }
        }
        queues_steady(&rounds[0].queues, &rounds[length].queues, queues_now, ordered_waiting, map_infos)
    }

    fn mask(&self, t: T) -> u64 {
        match self.terms.sort(t) {
            Sort::Scalar(s) | Sort::Array(s) | Sort::Map(s) => scalar_mask(s),
        }
    }

    /// The number of whole rounds before the first overflow and its line. The first round, the last
    /// whole one and the one that overflows are worked out with exact values, step by step.
    #[allow(clippy::too_many_arguments)]
    fn ends(
        &self,
        round: &[Taken],
        grows: &[Vec<Delta>],
        drew_deltas: &[Vec<u64>],
        vars: &[T],
        map_infos: &[Option<MapInfo>],
        nexts: &BTreeMap<usize, Vec<T>>,
        fixed: &Env,
    ) -> Option<(u64, u32)> {
        let at = |n: usize, v: usize, k: u64| {
            apply_delta(&round[n].from[v], &grows[n][v], k, self.mask(vars[v]), map_infos[v].as_ref())
        };
        let add_candidates = |rounds: &mut BTreeSet<u64>, from: u64, by: u64, most: u64| {
            if by == 0 {
                return;
            }
            for last in [(most - from) / by, (most / 2).saturating_sub(from) / by, from / (most - by).saturating_add(1)] {
                rounds.extend([last.saturating_sub(1), last, last.saturating_add(1)]);
            }
        };
        let mut rounds = BTreeSet::from([0]);
        for (n, v) in (0..round.len()).flat_map(|n| (0..vars.len()).map(move |v| (n, v))) {
            match (&round[n].from[v], &grows[n][v]) {
                (Value::Table(rows, _), Delta::Table(entries)) => {
                    let info = map_infos[v].as_ref()?;
                    for ((base_key, base_val), (kd, dv)) in rows.iter().zip(entries.iter()) {
                        for ((&bk, &dk), &km) in base_key.iter().zip(kd.iter()).zip(&info.key_masks) {
                            add_candidates(&mut rounds, bk, dk, km);
                        }
                        add_candidates(&mut rounds, *base_val, *dv, info.val_mask);
                    }
                }
                (base_val, Delta::Scalar(by_val)) => {
                    let ((base, rest), most) = (parts(base_val), self.mask(vars[v]));
                    for (k, by) in parts(by_val).0.into_iter().filter(|(_, by)| *by != 0) {
                        let from = base.get(&k).copied().unwrap_or(rest);
                        add_candidates(&mut rounds, from, by, most);
                    }
                }
                _ => return None,
            }
        }
        for (n, step_d) in drew_deltas.iter().enumerate() {
            for (&(t, base), &by) in round[n].drew.iter().zip(step_d) {
                add_candidates(&mut rounds, base, by, self.mask(t));
            }
        }
        for k in rounds {
            for (n, taken) in round.iter().enumerate() {
                let mut env = fixed.clone();
                for (v, &var) in vars.iter().enumerate() {
                    env.insert(var, at(n, v, k)?);
                }
                for (&(t, base), &dv) in taken.drew.iter().zip(&drew_deltas[n]) {
                    env.insert(t, Value::Word(base.wrapping_add(dv.wrapping_mul(k)) & self.mask(t)));
                }
                let mut unknown = false;
                let mut pick = |sort: Sort| {
                    unknown = true;
                    Value::zero(sort)
                };
                let step = &self.system.transitions[taken.step];
                let runs = step.when.iter().all(|t| self.terms.word(*t, &mut env, &mut pick) == 1);
                let hit = step.sites.iter().find(|s| s.kind.ends() && self.terms.word(s.when, &mut env, &mut pick) == 1);
                let hit = hit.map(|s| (s.kind, s.line));
                let leads = hit.is_some()
                    || (0..vars.len()).all(|v| {
                        let Some(expected) = (if n + 1 == round.len() { at(0, v, k.wrapping_add(1)) } else { at(n + 1, v, k) }) else {
                            return false;
                        };
                        plain(self.terms.value(nexts[&taken.step][v], &mut env, &mut pick)) == expected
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

    #[allow(clippy::too_many_arguments)]
    fn confirm(
        &mut self,
        prefix: usize,
        round: &[Taken],
        before: &[Taken],
        vars: &[T],
        map_infos: &[Option<MapInfo>],
        nexts: &BTreeMap<usize, Vec<T>>,
        fixed: &Env,
        drew_deltas: &[Vec<u64>],
    ) -> Result<Option<Gap>, Halt> {
        let system = self.system;
        let k = self.terms.fresh("the round", Sort::Scalar(Scalar::Bv(64)));
        let any = self.terms.fresh("any index", Sort::Scalar(Scalar::Bv(64)));
        let any_keys: Vec<Option<Vec<T>>> = map_infos
            .iter()
            .map(|info| {
                info.as_ref().map(|info| {
                    info.key_sorts
                        .iter()
                        .map(|&s| self.terms.fresh("any key", Sort::Scalar(s)))
                        .collect()
                })
            })
            .collect();
        let grows = |(at, was): (&Taken, &Taken)| -> Option<Vec<Delta>> {
            (0..vars.len())
                .map(|v| delta_of(&was.from[v], &at.from[v], self.mask(vars[v]), map_infos[v].as_ref()))
                .collect()
        };
        let Some(grows) = round.iter().zip(before).map(grows).collect::<Option<Vec<Vec<Delta>>>>() else {
            return Ok(None);
        };
        let mut constants: Vec<(T, u64)> = fixed.iter().map(|(t, v)| (*t, v.word())).collect();
        constants.sort_unstable();
        let mut z3 = self.solver()?;
        let mut hit: Option<u32> = None;
        for (n, taken) in round.iter().enumerate() {
            let (after, wrapped) = ((n + 1) % round.len(), n + 1 == round.len());
            let step = &system.transitions[taken.step];
            let mut given = Vec::new();
            for (t, v) in &constants {
                given.push(self.is(*t, *v));
            }
            for (&(t, base_v), &dv) in taken.drew.iter().zip(&drew_deltas[n]) {
                if dv == 0 {
                    given.push(self.is(t, base_v));
                } else {
                    let Sort::Scalar(s) = self.terms.sort(t) else { return Ok(None) };
                    let rhs = self.line(s, base_v, dv, k);
                    given.push(self.terms.eq(t, rhs));
                }
            }
            let mut held = HashMap::new();
            for (v, var) in vars.iter().enumerate() {
                let here = self.linear_value(*var, &taken.from[v], &grows[n][v], k, map_infos[v].as_ref());
                if self.terms.is_array(*var) || matches!(self.terms.sort(*var), Sort::Map(_)) {
                    held.insert(*var, here);
                } else {
                    given.push(self.terms.eq(*var, here));
                }
            }
            let mut leads: Vec<T> = step.when.iter().map(|t| self.terms.moved(*t, &mut held)).collect();
            for (v, var) in vars.iter().enumerate() {
                let Some(there_base) = (if wrapped {
                    apply_delta(&round[after].from[v], &grows[after][v], 1, self.mask(*var), map_infos[v].as_ref())
                } else {
                    Some(round[after].from[v].clone())
                }) else {
                    return Ok(None);
                };
                let there = self.linear_value(*var, &there_base, &grows[after][v], k, map_infos[v].as_ref());
                let next = self.terms.moved(nexts[&taken.step][v], &mut held);
                let (next, there) = if self.terms.is_array(*var) {
                    (self.terms.select(next, any), self.terms.select(there, any))
                } else if let Some(ref key_terms) = any_keys[v] {
                    (self.terms.get(next, key_terms), self.terms.get(there, key_terms))
                } else {
                    (next, there)
                };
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
        let Some((times, line)) = self.ends(round, &grows, drew_deltas, vars, map_infos, nexts, fixed) else {
            return Ok(None);
        };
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

    fn linear_value(&mut self, var: T, base: &Value, by: &Delta, k: T, map: Option<&MapInfo>) -> T {
        match (base, by) {
            (Value::Table(rows, rest), Delta::Table(entries)) => {
                let info = map.expect("map info for Table linear_value");
                let rest_t = self.line(info.val_sort, *rest, 0, k);
                let mut out = self.terms.constant_map(rest_t);
                for ((base_key, base_val), (kd, dv)) in rows.iter().zip(entries.iter()) {
                    let key_terms: Vec<T> = base_key
                        .iter()
                        .zip(kd.iter().zip(&info.key_sorts))
                        .map(|(&bk, (&dk, &ks))| self.line(ks, bk, dk, k))
                        .collect();
                    let val_t = self.line(info.val_sort, *base_val, *dv, k);
                    out = self.terms.put(out, &key_terms, val_t);
                }
                out
            }
            (base, Delta::Scalar(by)) => self.linear(var, base, by, k),
            _ => unreachable!("mismatched base and delta kind"),
        }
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
    use super::{
        apply_delta, changed, delta_of, delta_scaled, delta_still, grown, plain, scalar_mask,
        Delta, MapInfo, Scalar, Value,
    };
    use std::collections::BTreeMap;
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

    #[test]
    fn table_delta_scales_and_detects_key_collisions() {
        let info = MapInfo {
            key_sorts: vec![Scalar::Bv(64), Scalar::Bv(8)],
            key_masks: vec![u64::MAX, 255],
            val_sort: Scalar::Bv(64),
            val_mask: scalar_mask(Scalar::Bv(64)),
        };
        let tbl = |entries: &[(&[u64], u64)]| {
            let map: BTreeMap<Vec<u64>, u64> = entries.iter().map(|(k, v)| (k.to_vec(), *v)).collect();
            Value::Table(Arc::new(map), 0)
        };
        let a = tbl(&[(&[10, 1], 1), (&[20, 2], 1)]);
        let b = tbl(&[(&[11, 1], 1), (&[22, 2], 1)]);
        let d = delta_of(&a, &b, u64::MAX, Some(&info)).unwrap();
        assert!(!delta_still(&d));
        assert_eq!(d, Delta::Table(vec![(vec![1, 0], 0), (vec![2, 0], 0)]));
        let d2 = delta_scaled(&d, 2, u64::MAX, Some(&info));
        assert_eq!(d2, Delta::Table(vec![(vec![2, 0], 0), (vec![4, 0], 0)]));
        assert_eq!(
            apply_delta(&a, &d, 5, u64::MAX, Some(&info)),
            Some(tbl(&[(&[15, 1], 1), (&[30, 2], 1)]))
        );
        let colliding = Delta::Table(vec![(vec![10, 1], 0), (vec![0, 0], 0)]);
        assert_eq!(apply_delta(&a, &colliding, 1, u64::MAX, Some(&info)), None);
    }
}
