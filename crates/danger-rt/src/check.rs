use std::collections::{HashMap, VecDeque};
use std::fmt::Debug;
use std::hash::{Hash, Hasher};
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::sync::Mutex;
use std::time::Instant;

use crate::oracle::Oracle;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Status {
    Ran,
    Blocked,
    Done,
}

pub struct Invariant<S> {
    pub name: String,
    pub holds: Box<dyn Fn(&S) -> bool>,
}

/// `p ~> q`: whenever `p` holds, `q` holds then or later, on every weakly fair behavior.
pub struct LeadsTo<S> {
    pub name: String,
    pub p: Box<dyn Fn(&S) -> bool>,
    pub q: Box<dyn Fn(&S) -> bool>,
}

pub trait Refinement<S> {
    fn name(&self) -> &str;
    fn check_init(&self, s: &S) -> Result<(), String>;
    fn check_step(&self, from: &S, to: &S) -> Result<(), String>;
}

/// A TLA+ refinement: `map` sends each concrete state to an abstract one, which must satisfy
/// `init` initially and take a `next` step or stutter on every concrete step.
pub struct RefinementOf<S, A> {
    pub name: String,
    pub map: fn(&S) -> A,
    pub init: fn(&A) -> bool,
    pub next: fn(&A, &A) -> bool,
}

impl<S, A: PartialEq + Debug> Refinement<S> for RefinementOf<S, A> {
    fn name(&self) -> &str {
        &self.name
    }

    fn check_init(&self, s: &S) -> Result<(), String> {
        let a = (self.map)(s);
        if (self.init)(&a) {
            Ok(())
        } else {
            Err(format!("the initial state maps to {a:?}, which the abstract Init rejects"))
        }
    }

    fn check_step(&self, from: &S, to: &S) -> Result<(), String> {
        let (a, b) = ((self.map)(from), (self.map)(to));
        if a == b || (self.next)(&a, &b) {
            Ok(())
        } else {
            Err(format!("the step maps {a:?} -> {b:?}, which is neither a stutter nor an abstract Next step"))
        }
    }
}

pub trait Model {
    type State: Clone + Eq + Hash + Debug;

    fn init() -> Self::State;
    fn processes(s: &Self::State) -> usize;
    fn process_name(pid: usize) -> String;
    fn is_daemon(pid: usize) -> bool;
    fn is_fair(pid: usize) -> bool;
    fn is_done(s: &Self::State, pid: usize) -> bool;
    fn step(s: &mut Self::State, pid: usize, oracle: &mut Oracle) -> Status;
    fn location(s: &Self::State, pid: usize) -> String;
    fn describe(s: &Self::State) -> Vec<(String, String)>;
    fn invariants() -> Vec<Invariant<Self::State>>;
    fn properties() -> Vec<LeadsTo<Self::State>>;
    fn refinements() -> Vec<Box<dyn Refinement<Self::State>>>;
}

pub struct Options {
    pub max_states: usize,
    pub check_liveness: bool,
}

impl Options {
    pub fn from_args() -> Self {
        let mut options = Options { max_states: 20_000_000, check_liveness: true };
        let mut args = std::env::args().skip(1);
        while let Some(arg) = args.next() {
            match arg.as_str() {
                "--max-states" => {
                    options.max_states = args.next().and_then(|v| v.parse().ok()).expect("--max-states takes a number")
                }
                "--no-liveness" => options.check_liveness = false,
                other => panic!("unknown checker option {other}"),
            }
        }
        options
    }
}

#[derive(Clone, Copy)]
struct Edge {
    to: u32,
    pid: u16,
}

const NO_PARENT: u32 = u32::MAX;

struct Graph<S> {
    states: Vec<S>,
    index: HashMap<u128, u32>,
    parent: Vec<(u32, u16)>,
    edges: Vec<Vec<Edge>>,
    enabled: Vec<u64>,
}

fn fingerprint<S: Hash>(s: &S) -> u128 {
    let mut a = std::collections::hash_map::DefaultHasher::new();
    0xd4u8.hash(&mut a);
    s.hash(&mut a);
    let mut b = std::collections::hash_map::DefaultHasher::new();
    0x5au8.hash(&mut b);
    s.hash(&mut b);
    ((a.finish() as u128) << 64) | b.finish() as u128
}

static PANIC_MESSAGE: Mutex<Option<String>> = Mutex::new(None);

fn silence_panics() {
    std::panic::set_hook(Box::new(|info| {
        let payload = info.payload();
        let message = payload
            .downcast_ref::<&str>()
            .map(|s| s.to_string())
            .or_else(|| payload.downcast_ref::<String>().cloned())
            .unwrap_or_else(|| "panic".to_string());
        let place = info.location().map(|l| format!(" (generated {}:{})", l.file(), l.line())).unwrap_or_default();
        *PANIC_MESSAGE.lock().unwrap() = Some(format!("{message}{place}"));
    }));
}

enum Verdict {
    Pass,
    Fail,
    Incomplete,
}

pub fn check<M: Model>(name: &str, options: Options) {
    silence_panics();
    let started = Instant::now();
    let verdict = explore::<M>(name, &options);
    let seconds = started.elapsed().as_secs_f64();
    match verdict {
        Verdict::Pass => {
            println!("\nRESULT: PASS ({seconds:.2}s)");
            std::process::exit(0)
        }
        Verdict::Fail => {
            println!("\nRESULT: FAIL ({seconds:.2}s)");
            std::process::exit(1)
        }
        Verdict::Incomplete => {
            println!("\nRESULT: INCOMPLETE, the state bound was reached ({seconds:.2}s)");
            std::process::exit(2)
        }
    }
}

fn explore<M: Model>(name: &str, options: &Options) -> Verdict {
    let init = M::init();
    let processes = M::processes(&init);
    assert!(processes <= 64, "the prototype checker supports at most 64 processes");
    let invariants = M::invariants();
    let properties = if options.check_liveness { M::properties() } else { Vec::new() };
    let refinements = M::refinements();
    let keep_edges = !properties.is_empty();
    println!(
        "danger check {name}: {processes} processes, {} invariants, {} liveness properties, {} refinements",
        invariants.len(),
        properties.len(),
        refinements.len()
    );

    let mut graph = Graph::<M::State> {
        states: Vec::new(),
        index: HashMap::new(),
        parent: Vec::new(),
        edges: Vec::new(),
        enabled: Vec::new(),
    };
    graph.index.insert(fingerprint(&init), 0);
    graph.states.push(init);
    graph.parent.push((NO_PARENT, 0));
    graph.edges.push(Vec::new());
    graph.enabled.push(0);

    if let Some(broken) = invariants.iter().find(|inv| !(inv.holds)(&graph.states[0])) {
        println!("\nINVARIANT VIOLATED: `{}` fails in the initial state", broken.name);
        print_trace::<M>(&graph, 0);
        return Verdict::Fail;
    }
    for refinement in &refinements {
        if let Err(why) = refinement.check_init(&graph.states[0]) {
            println!("\nREFINEMENT VIOLATED: `{}`: {why}", refinement.name());
            print_trace::<M>(&graph, 0);
            return Verdict::Fail;
        }
    }

    let mut transitions: u64 = 0;
    let mut next = 0usize;
    while next < graph.states.len() {
        if graph.states.len() > options.max_states {
            println!("stopped after {} states", graph.states.len());
            return Verdict::Incomplete;
        }
        let current = next as u32;
        next += 1;
        let state = graph.states[current as usize].clone();
        let mut enabled = 0u64;
        for pid in 0..processes {
            let mut prefix = Vec::new();
            loop {
                let mut successor = state.clone();
                let mut oracle = Oracle::new(prefix);
                let outcome = catch_unwind(AssertUnwindSafe(|| M::step(&mut successor, pid, &mut oracle)));
                let status = match outcome {
                    Ok(status) => status,
                    Err(_) => {
                        let message = PANIC_MESSAGE.lock().unwrap().take().unwrap_or_default();
                        println!(
                            "\nASSERTION FAILED in {} at {}: {message}",
                            M::process_name(pid),
                            M::location(&state, pid)
                        );
                        if !oracle.choices_made().is_empty() {
                            println!("  (nondeterministic choices in the failing step: {:?})", oracle.choices_made());
                        }
                        print_trace::<M>(&graph, current);
                        println!("  then {} fails in its next step from {}", M::process_name(pid), M::location(&state, pid));
                        return Verdict::Fail;
                    }
                };
                if status != Status::Ran {
                    break;
                }
                enabled |= 1 << pid;
                transitions += 1;
                let print_and_fail = |graph: &Graph<M::State>, at: u32, headline: String| {
                    println!("\n{headline}");
                    print_trace::<M>(graph, at);
                    Verdict::Fail
                };
                let fp = fingerprint(&successor);
                let target = match graph.index.get(&fp) {
                    Some(&id) => id,
                    None => {
                        let id = graph.states.len() as u32;
                        graph.index.insert(fp, id);
                        graph.states.push(successor);
                        graph.parent.push((current, pid as u16));
                        graph.edges.push(Vec::new());
                        graph.enabled.push(0);
                        let fresh = &graph.states[id as usize];
                        if let Some(broken) = invariants.iter().find(|inv| !(inv.holds)(fresh)) {
                            return print_and_fail(&graph, id, format!("INVARIANT VIOLATED: `{}`", broken.name));
                        }
                        if graph.states.len() % 500_000 == 0 {
                            println!("  {} states, {} queued", graph.states.len(), graph.states.len() - next);
                        }
                        id
                    }
                };
                for refinement in &refinements {
                    if let Err(why) =
                        refinement.check_step(&graph.states[current as usize], &graph.states[target as usize])
                    {
                        let headline = format!(
                            "REFINEMENT VIOLATED: `{}`: {why}\n  (by {} stepping from {})",
                            refinement.name(),
                            M::process_name(pid),
                            M::location(&state, pid)
                        );
                        println!("\n{headline}");
                        print_trace::<M>(&graph, current);
                        return Verdict::Fail;
                    }
                }
                if keep_edges {
                    graph.edges[current as usize].push(Edge { to: target, pid: pid as u16 });
                }
                match oracle.next_prefix() {
                    Some(p) => prefix = p,
                    None => break,
                }
            }
        }
        graph.enabled[current as usize] = enabled;
        if enabled == 0 {
            let stuck: Vec<usize> =
                (0..processes).filter(|&pid| !M::is_daemon(pid) && !M::is_done(&state, pid)).collect();
            if !stuck.is_empty() {
                println!("\nDEADLOCK: no process can take a step, and these have not finished:");
                for pid in stuck {
                    println!("  {} blocked at {}", M::process_name(pid), M::location(&state, pid));
                }
                print_trace::<M>(&graph, current);
                return Verdict::Fail;
            }
        }
    }
    println!(
        "explored {} distinct states, {transitions} transitions; no invariant, assertion, deadlock or refinement violation",
        graph.states.len()
    );

    let mut verdict = Verdict::Pass;
    for property in &properties {
        if !check_leads_to::<M>(&graph, property, processes) {
            verdict = Verdict::Fail;
        }
    }
    verdict
}

fn path_to_root(graph: &Graph<impl Sized>, mut at: u32) -> Vec<u32> {
    let mut path = vec![at];
    while graph.parent[at as usize].0 != NO_PARENT {
        at = graph.parent[at as usize].0;
        path.push(at);
    }
    path.reverse();
    path
}

fn print_trace<M: Model>(graph: &Graph<M::State>, at: u32) {
    let path = path_to_root(graph, at);
    let steps: Vec<(u32, u16)> = path.windows(2).map(|w| (w[1], graph.parent[w[1] as usize].1)).collect();
    print_behavior::<M>(graph, path[0], &steps, None);
}

fn print_behavior<M: Model>(graph: &Graph<M::State>, start: u32, steps: &[(u32, u16)], loop_from: Option<usize>) {
    let mut previous = M::describe(&graph.states[start as usize]);
    println!("\nCounterexample ({} steps). Initial state:", steps.len());
    for (key, value) in &previous {
        println!("    {key} = {value}");
    }
    let mut from = start;
    for (number, &(to, pid)) in steps.iter().enumerate() {
        if loop_from == Some(number) {
            println!("  ---- the behavior repeats from here forever ----");
        }
        let pid = pid as usize;
        println!(
            "  {:>3}. {}  {}  ->  {}",
            number + 1,
            M::process_name(pid),
            M::location(&graph.states[from as usize], pid),
            M::location(&graph.states[to as usize], pid)
        );
        let current = M::describe(&graph.states[to as usize]);
        for ((key, old), (_, new)) in previous.iter().zip(current.iter()) {
            if old != new && !key.ends_with(".pc") {
                println!("         {key}: {old}  ->  {new}");
            }
        }
        previous = current;
        from = to;
    }
}

fn check_leads_to<M: Model>(graph: &Graph<M::State>, property: &LeadsTo<M::State>, processes: usize) -> bool {
    let count = graph.states.len();
    let q: Vec<bool> = graph.states.iter().map(|s| (property.q)(s)).collect();
    let mut pending_parent = vec![NO_PARENT; count];
    let mut pending = vec![false; count];
    let mut queue = VecDeque::new();
    for (id, s) in graph.states.iter().enumerate() {
        if !q[id] && (property.p)(s) {
            pending[id] = true;
            queue.push_back(id as u32);
        }
    }
    let triggers = queue.len();
    while let Some(at) = queue.pop_front() {
        for edge in &graph.edges[at as usize] {
            let to = edge.to as usize;
            if !q[to] && !pending[to] {
                pending[to] = true;
                pending_parent[to] = at;
                queue.push_back(edge.to);
            }
        }
    }

    let explain_prefix = |entry: u32| -> Vec<(u32, u16)> {
        let mut tail = Vec::new();
        let mut at = entry;
        while pending_parent[at as usize] != NO_PARENT {
            let before = pending_parent[at as usize];
            let pid = graph.edges[before as usize].iter().find(|e| e.to == at).map_or(0, |e| e.pid);
            tail.push((at, pid));
            at = before;
        }
        tail.reverse();
        let root_path = path_to_root(graph, at);
        let mut steps: Vec<(u32, u16)> =
            root_path.windows(2).map(|w| (w[1], graph.parent[w[1] as usize].1)).collect();
        steps.extend(tail);
        steps
    };

    for id in 0..count {
        if pending[id] && graph.enabled[id] == 0 {
            println!("\nLIVENESS VIOLATED: `{}`: the system halts before the goal holds", property.name);
            let steps = explain_prefix(id as u32);
            print_behavior::<M>(graph, 0, &steps, None);
            println!("  (no process can move again)");
            return false;
        }
    }

    for component in strongly_connected(graph, &pending) {
        let members: std::collections::HashSet<u32> = component.iter().copied().collect();
        let mut stepped = 0u64;
        let mut has_internal_edge = false;
        let mut sometimes_disabled = 0u64;
        for &s in &component {
            sometimes_disabled |= !graph.enabled[s as usize];
            for edge in &graph.edges[s as usize] {
                if members.contains(&edge.to) {
                    has_internal_edge = true;
                    stepped |= 1 << edge.pid;
                }
            }
        }
        if !has_internal_edge {
            continue;
        }
        let starved = (0..processes)
            .filter(|&pid| M::is_fair(pid) && stepped & (1 << pid) == 0 && sometimes_disabled & (1 << pid) == 0)
            .count();
        if starved > 0 {
            continue;
        }
        println!(
            "\nLIVENESS VIOLATED: `{}`: a weakly fair behavior cycles forever without reaching the goal",
            property.name
        );
        let entry = component[0];
        let mut steps = explain_prefix(entry);
        let loop_from = steps.len();
        steps.extend(fair_cycle(graph, entry, &members, stepped));
        print_behavior::<M>(graph, 0, &steps, Some(loop_from));
        return false;
    }
    println!("liveness `{}` holds ({triggers} states where it is triggered)", property.name);
    true
}

fn fair_cycle(graph: &Graph<impl Sized>, entry: u32, members: &std::collections::HashSet<u32>, stepped: u64) -> Vec<(u32, u16)> {
    let shortest = |from: u32, goal: &dyn Fn(u32, Edge) -> bool| -> Vec<(u32, u16)> {
        let mut parent: HashMap<u32, (u32, u16)> = HashMap::new();
        let mut queue = VecDeque::from([from]);
        let mut seen = std::collections::HashSet::from([from]);
        while let Some(at) = queue.pop_front() {
            for &edge in &graph.edges[at as usize] {
                if !members.contains(&edge.to) {
                    continue;
                }
                if goal(at, edge) {
                    let mut path = vec![(edge.to, edge.pid)];
                    let mut cursor = at;
                    while cursor != from {
                        let (before, pid) = parent[&cursor];
                        path.push((cursor, pid));
                        cursor = before;
                    }
                    path.reverse();
                    return path;
                }
                if seen.insert(edge.to) {
                    parent.insert(edge.to, (at, edge.pid));
                    queue.push_back(edge.to);
                }
            }
        }
        Vec::new()
    };
    let mut cycle = Vec::new();
    let mut at = entry;
    for pid in 0..64u16 {
        if stepped & (1 << pid) != 0 {
            let leg = shortest(at, &|_, e: Edge| e.pid == pid);
            if let Some(&(end, _)) = leg.last() {
                at = end;
            }
            cycle.extend(leg);
        }
    }
    if at != entry || cycle.is_empty() {
        cycle.extend(shortest(at, &|_, e: Edge| e.to == entry));
    }
    cycle
}

fn strongly_connected(graph: &Graph<impl Sized>, inside: &[bool]) -> Vec<Vec<u32>> {
    let count = graph.states.len();
    let mut index = vec![u32::MAX; count];
    let mut low = vec![0u32; count];
    let mut on_stack = vec![false; count];
    let mut stack = Vec::new();
    let mut components = Vec::new();
    let mut counter = 0u32;
    for root in 0..count {
        if !inside[root] || index[root] != u32::MAX {
            continue;
        }
        let mut work: Vec<(u32, usize)> = vec![(root as u32, 0)];
        index[root] = counter;
        low[root] = counter;
        counter += 1;
        stack.push(root as u32);
        on_stack[root] = true;
        while let Some(&mut (v, ref mut next_edge)) = work.last_mut() {
            let edges = &graph.edges[v as usize];
            if *next_edge < edges.len() {
                let w = edges[*next_edge].to as usize;
                *next_edge += 1;
                if !inside[w] {
                    continue;
                }
                if index[w] == u32::MAX {
                    index[w] = counter;
                    low[w] = counter;
                    counter += 1;
                    stack.push(w as u32);
                    on_stack[w] = true;
                    work.push((w as u32, 0));
                } else if on_stack[w] {
                    low[v as usize] = low[v as usize].min(index[w]);
                }
            } else {
                work.pop();
                if let Some(&(parent, _)) = work.last() {
                    low[parent as usize] = low[parent as usize].min(low[v as usize]);
                }
                if low[v as usize] == index[v as usize] {
                    let mut component = Vec::new();
                    loop {
                        let w = stack.pop().unwrap();
                        on_stack[w as usize] = false;
                        component.push(w);
                        if w == v {
                            break;
                        }
                    }
                    components.push(component);
                }
            }
        }
    }
    components
}
