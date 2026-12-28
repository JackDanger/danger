//! Searches small instances of the program for a real run that reaches a state.

use std::collections::{BTreeMap, HashSet, VecDeque};

use super::super::eval::Val;
use super::super::facts::{reads, unknown, view, View};
use super::super::steps::{System, Transition};
use super::super::term::{Env, Scalar, Sort, Terms, Value, T};
use super::stuck;
use super::written::Names;

const STATES: usize = 6000;
/// How often a step that draws a value is taken from one state.
const DRAWS: usize = 6;
/// The elements that [`Terms::value`] computes exactly.
const EXACT: u64 = 64;

/// The steps of a run and the state it ends in.
#[derive(Clone)]
pub struct Run {
    /// The value of each param.
    pub values: Vec<(String, u64)>,
    pub steps: Vec<String>,
    pub ends: Vec<String>,
}

impl Run {
    pub fn text(&self) -> String {
        let mut out = Vec::new();
        if !self.values.is_empty() {
            let values: Vec<String> = self
                .values
                .iter()
                .map(|(n, v)| format!("{n} = {v}"))
                .collect();
            out.push(format!("    with {}", values.join(", ")));
        }
        out.extend(
            self.steps
                .iter()
                .enumerate()
                .map(|(n, s)| format!("    {:>3}. {s}", n + 1)),
        );
        out.push(format!(
            "    reaches\n        {}",
            self.ends.join("\n        ")
        ));
        out.join("\n")
    }
}

struct Node {
    state: Vec<Option<Value>>,
    from: Option<(usize, usize)>,
}

/// The leaves of `state`, which is `v`, in the order of `like`.
fn leaves(like: &View, v: &View, state: &super::super::eval::State) -> Vec<Option<T>> {
    let mut out: Vec<Option<T>> = Vec::new();
    out.extend(like.globals.keys().map(|k| v.globals.get(k).map(|l| l.0)));
    let whole = v.whole();
    out.extend(like.whole().keys().map(|k| whole.get(k).map(|l| l.0)));
    out.extend(like.maps.keys().map(|k| v.maps.get(k).copied()));
    for (k, slot) in like.slots.iter().enumerate() {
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

/// A shortest run found to a state in which `bad` holds. `bad` reads the state of `system`.
///
/// Nothing is reported where the model of a step admits more than the program does.
pub fn reach(terms: &Terms, system: &System<'_>, names: &Names, bad: T) -> Option<Run> {
    if !system.world.weak.is_empty()
        || !system.world.mail.families.is_empty()
        || system
            .state
            .globals
            .values()
            .any(|v| matches!(v, Val::Opaque(_)))
    {
        return None;
    }
    let now = view(terms, &system.state);
    let every = || system.transitions.iter().chain(&system.mirrored);
    let states: Vec<_> = std::iter::once(&system.init)
        .chain(every().map(|s| &s.next))
        .collect();
    let unknown = unknown(terms, &system.state, &states);
    if reads(terms, bad, &unknown) {
        return None;
    }
    let follows = |s: &Transition| {
        let ends = s.sites.iter().filter(|s| s.kind.ends()).map(|s| s.when);
        !s.when
            .iter()
            .copied()
            .chain(ends)
            .any(|t| reads(terms, t, &unknown))
    };
    let vars = leaves(&now, &now, &system.state);
    let known = |after: Vec<Option<T>>| -> Vec<Option<T>> {
        after
            .into_iter()
            .zip(&vars)
            .map(|(t, var)| t.filter(|_| var.is_none_or(|var| !unknown.contains(&var))))
            .collect()
    };
    let first = known(leaves(&now, &view(terms, &system.init), &system.init));
    let steps: Vec<(&Transition, Vec<Option<T>>)> = every()
        .filter(|s| follows(s))
        .map(|s| (s, known(leaves(&now, &view(terms, &s.next), &s.next))))
        .collect();
    let mut seed = 0x9e37_79b9_7f4a_7c15u64;
    let mut roll = move || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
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
            Sort::Scalar(_) => Value::Word(roll() % 4),
            Sort::Array(_) => Value::Words(BTreeMap::new(), roll() % 2),
            Sort::Map(_) => Value::Table(BTreeMap::new(), 0),
        };
        let mut counts: BTreeMap<usize, u64> = BTreeMap::new();
        let mut large = false;
        for slot in &system.state.slots {
            let shape = &system.world.procs[slot.set];
            if shape.symbolic {
                let (lo, hi) = (
                    terms.value(shape.lo, &mut fixed, &mut pick).word(),
                    terms.value(shape.hi, &mut fixed, &mut pick).word(),
                );
                let k = counts.entry(slot.set).or_default();
                fixed.insert(slot.index, Value::Word(lo.wrapping_add(*k)));
                fixed.insert(
                    slot.exists,
                    Value::Word(u64::from(lo.wrapping_add(*k) < hi)),
                );
                *k += 1;
            }
        }
        for v in system
            .state
            .globals
            .values()
            .chain(system.state.slots.iter().flat_map(|s| s.locals.values()))
        {
            if let Val::Words { len, .. } = v {
                large |= terms.value(*len, &mut fixed, &mut pick).word() > EXACT;
            }
        }
        let mut memo = fixed.clone();
        memo.extend(system.state.slots.iter().map(|s| (s.pc, Value::Word(0))));
        large |= system.start_drawn
            || system
                .start_sites
                .iter()
                .any(|s| s.kind.ends() && terms.value(s.when, &mut memo, &mut pick).word() == 1);
        if large {
            continue;
        }
        let mut drew = false;
        let mut started = |s: Sort| {
            drew = true;
            pick(s)
        };
        let start: Vec<Option<Value>> = first
            .iter()
            .map(|t| t.map(|t| terms.value(t, &mut memo, &mut started)))
            .collect();
        if drew
            && first.iter().flatten().any(|t| {
                terms
                    .constants(&[*t])
                    .iter()
                    .any(|c| !fixed.contains_key(c) && !absent(terms, *c))
            })
        {
            continue;
        }
        let mut here = fixed.clone();
        here.extend(
            vars.iter()
                .zip(&start)
                .filter_map(|(var, v)| Some(((*var)?, v.clone()?))),
        );
        if system
            .shape
            .iter()
            .any(|t| terms.value(*t, &mut here, &mut pick).word() == 0)
        {
            continue;
        }
        let mut seen: HashSet<String> = HashSet::from([format!("{start:?}")]);
        let mut nodes = vec![Node {
            state: start,
            from: None,
        }];
        let mut queue = VecDeque::from([0]);
        while let Some(n) = queue.pop_front() {
            let mut env = fixed.clone();
            for (var, v) in vars.iter().zip(&nodes[n].state) {
                if let (Some(var), Some(v)) = (var, v) {
                    env.insert(*var, v.clone());
                }
            }
            let mut unsure = false;
            let mut guess = |s: Sort| {
                unsure = true;
                pick(s)
            };
            if terms.value(bad, &mut env.clone(), &mut guess).word() == 1 && !unsure {
                return Some(retrace(terms, system, names, &nodes, n, &steps, &env));
            }
            for (k, (step, after)) in steps.iter().enumerate() {
                for _ in 0..DRAWS {
                    let mut here = env.clone();
                    let mut drew = false;
                    let mut choose = |s: Sort| {
                        drew = true;
                        pick(s)
                    };
                    let runs = step
                        .when
                        .iter()
                        .all(|t| terms.value(*t, &mut here, &mut choose).word() == 1)
                        && !step.drawn
                        && !step.sites.iter().any(|s| {
                            s.kind.ends() && terms.value(s.when, &mut here, &mut choose).word() == 1
                        });
                    if runs && nodes.len() < STATES {
                        let state: Vec<Option<Value>> = after
                            .iter()
                            .map(|t| t.map(|t| terms.value(t, &mut here, &mut choose)))
                            .collect();
                        if seen.insert(format!("{state:?}")) {
                            queue.push_back(nodes.len());
                            nodes.push(Node {
                                state,
                                from: Some((n, k)),
                            });
                        }
                    }
                    if !drew {
                        break;
                    }
                }
            }
        }
    }
    None
}

/// Whether the constant only fills an option that holds nothing.
fn absent(terms: &Terms, t: T) -> bool {
    terms
        .name_of(t)
        .is_some_and(|n| n == "absent" || n.contains(".unwrap"))
}

fn retrace(
    terms: &Terms,
    system: &System<'_>,
    names: &Names,
    nodes: &[Node],
    end: usize,
    steps: &[(&Transition, Vec<Option<T>>)],
    env: &Env,
) -> Run {
    let mut taken = Vec::new();
    let mut at = end;
    while let Some((before, k)) = nodes[at].from {
        let step = steps[k].0;
        let slot = &system.state.slots[step.slot];
        let shape = &system.world.procs[slot.set];
        let index = terms
            .as_bv(slot.index)
            .or_else(|| env.get(&slot.index).map(Value::word))
            .unwrap_or(0);
        let who = if shape.domain.is_some() {
            format!("{}[{index}]", shape.name)
        } else {
            shape.name.clone()
        };
        let l = &system.locations[slot.set][step.from];
        taken.push(format!("{who} at line {} (`{}`)", l.line, l.text));
        at = before;
    }
    taken.reverse();
    let mut known = env.clone();
    let mut none = |_: Sort| Value::Word(0);
    let ends = stuck::state(terms, system, names, &mut |t| {
        let lacks = terms.is_constant(t) && !env.contains_key(&t);
        (!lacks).then(|| terms.value(t, &mut known, &mut none).word())
    });
    let values = system
        .params
        .iter()
        .map(|(n, t, _)| (n.clone(), env.get(t).map_or(0, Value::word)))
        .collect();
    Run {
        values,
        steps: taken,
        ends,
    }
}
