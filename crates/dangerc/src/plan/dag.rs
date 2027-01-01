//! Family order is topological, not a barrier. The scheduler sees just
//! individual predecessor counts, never a family or wave boundary.
use super::arithmetic::Env;
use super::parse::{Plan, Selection};
use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;

pub(super) struct Node<'a> {
    pub family: &'a str,
    pub index: usize,
    pub resource: &'a str,
    pub after: Vec<usize>,
}
pub(super) struct Dag<'a> {
    pub env: Env,
    pub nodes: Vec<Node<'a>>,
    pub width: u64,
    pub work: Env,
}

impl Plan {
    pub(super) fn bind(&self, args: &[u64]) -> Result<Dag<'_>, String> {
        if args.len() != self.params.len() {
            return Err("wrong number of plan arguments".into());
        }
        let mut env = Env::new();
        for ((key, positive), &arg) in self.params.iter().zip(args) {
            if *positive && arg == 0 {
                return Err(format!("Width `{key}` must be positive"));
            }
            env.insert(key.clone(), arg);
        }
        let width = self.width.eval(&env)?;
        if width == 0 {
            return Err("schedule width must be positive".into());
        }
        let mut nodes = Vec::new();
        let mut work = Env::new();
        let mut ranges = BTreeMap::<&str, Range<usize>>::new();
        let mut edges = 0;
        for f in &self.effects {
            let count = f.count.eval(&env)?;
            if count > 1_000_000 - nodes.len() as u64 {
                return Err("plan exceeds one million nodes".into());
            }
            *work.entry(f.resource.clone()).or_default() += count;
            let start = nodes.len();
            let mut inputs = Vec::new();
            for (name, selection) in &f.after {
                if matches!(selection, Selection::Prev) {
                    inputs.push((None, selection));
                    continue;
                }
                let range = &ranges[name.as_str()];
                let valid = match selection {
                    Selection::Same => count == range.len() as u64,
                    Selection::One(i) => *i < range.len() as u64,
                    Selection::All => true,
                    Selection::Prev => true,
                };
                if !valid {
                    return Err(format!(
                        "invalid dependency {} after {name}: index or cardinality mismatch",
                        f.name
                    ));
                }
                inputs.push((Some(range), selection));
            }
            for index in 0..count as usize {
                let mut after = Vec::new();
                for &(range, selection) in &inputs {
                    let span = match selection {
                        Selection::Prev => {
                            if index == 0 {
                                continue;
                            }
                            let prev = start + index - 1;
                            prev..prev + 1
                        }
                        Selection::Same => {
                            let range = range.unwrap();
                            range.start + index..range.start + index + 1
                        }
                        Selection::One(i) => {
                            let range = range.unwrap();
                            let k = range.start + *i as usize;
                            k..k + 1
                        }
                        Selection::All => range.unwrap().clone(),
                    };
                    edges += span.len();
                    if edges > 4_000_000 {
                        return Err("plan exceeds four million edges".into());
                    }
                    after.extend(span);
                }
                after.sort_unstable();
                if after.windows(2).any(|w| w[0] == w[1]) {
                    return Err(format!("duplicate dependency of {}", f.name));
                }
                nodes.push(Node {
                    family: &f.name,
                    index,
                    resource: &f.resource,
                    after,
                });
            }
            ranges.insert(&f.name, start..nodes.len());
        }
        Ok(Dag {
            env,
            nodes,
            width,
            work,
        })
    }
}

pub(super) enum Dispatch<'a> {
    Greedy,
    Serial,
    Trace(&'a str),
}
pub(super) struct Run {
    pub rounds: Vec<Vec<usize>>,
    pub violation: Option<String>,
}

impl Dag<'_> {
    // A path through other resources still carries the earlier latency.
    pub(super) fn depth(&self, resource: Option<&str>) -> u64 {
        let mut end = Vec::with_capacity(self.nodes.len());
        for node in &self.nodes {
            let start = node.after.iter().map(|&id| end[id]).max().unwrap_or(0u64);
            end.push(start + u64::from(resource.is_none_or(|r| r == node.resource)));
        }
        end.into_iter().max().unwrap_or(0)
    }

    pub(super) fn dispatch(&self, mode: Dispatch, required: u64) -> Result<Run, String> {
        let mut pending = Vec::new();
        let mut ready = BTreeSet::new();
        let mut children = vec![Vec::new(); self.nodes.len()];
        for (id, node) in self.nodes.iter().enumerate() {
            pending.push(node.after.len());
            if node.after.is_empty() {
                ready.insert(id);
            }
            for &parent in &node.after {
                children[parent].push(id);
            }
        }
        let mut trace = if let Dispatch::Trace(text) = mode {
            Some(text.lines())
        } else {
            None
        };
        let mut run = Run {
            rounds: Vec::new(),
            violation: None,
        };
        while !ready.is_empty() {
            let available = ready.len() as u64;
            let limit = self.width.min(available) as usize;
            let round = run.rounds.len();
            let active = if let Some(lines) = &mut trace {
                let line = lines
                    .next()
                    .ok_or_else(|| format!("incomplete trace at round {round}"))?;
                let mut ids = Vec::new();
                for event in line.split_whitespace() {
                    let (id, r) = event.split_once(':').ok_or("expected node_id:resource")?;
                    let id = id.parse::<usize>().map_err(|_| "invalid node id")?;
                    if self.nodes.get(id).is_none_or(|n| n.resource != r) {
                        return Err(format!("unknown node or wrong resource: {event}"));
                    }
                    ids.push(id);
                }
                if ids.is_empty() {
                    return Err(format!("idle round {round}"));
                }
                ids
            } else {
                ready
                    .iter()
                    .take(if matches!(mode, Dispatch::Serial) {
                        1
                    } else {
                        limit
                    })
                    .copied()
                    .collect()
            };
            if active.len() > limit {
                return Err(format!("round {round} exceeds width or ready count"));
            }
            if active.len() as u64 != required.min(available) && run.violation.is_none() {
                run.violation = Some(format!(
                    "round {round}: active={}, ready={available}, required={}",
                    active.len(),
                    required.min(available)
                ));
            }
            // Validate the entire round against the pre-state before releasing any child.
            for &id in &active {
                if !ready.remove(&id) {
                    return Err(format!("node {id} not ready or repeated at round {round}"));
                }
            }
            for &id in &active {
                for &child in &children[id] {
                    pending[child] -= 1;
                    if pending[child] == 0 {
                        ready.insert(child);
                    }
                }
            }
            run.rounds.push(active);
        }
        if trace.is_some_and(|mut lines| lines.next().is_some()) {
            return Err("extra trace rounds".into());
        }
        Ok(run)
    }
}
